import OMAStatements.S_mo_513751
import Mathlib

-- Problem: mo-513751
-- Upstream: https://mathoverflow.net/questions/513751
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_513751
namespace OMA.Aux_mo_513751

variable {K : GlobTwoCat}

def R (K : GlobTwoCat) (f g : K.Cell1) :=
  ∃ a b : K.Cell2, K.src2 a = f ∧ K.tgt2 a = g ∧ K.src2 b = g ∧ K.tgt2 b = f ∧
    K.vcomp a b = K.id2 f ∧ K.vcomp b a = K.id2 g

variable {f g h i : K.Cell1}

lemma reflR (f : K.Cell1) : R K f f := by
  have e := K.vcomp_id_left (K.id2 f)
  rw [K.src2_id2] at e
  exact ⟨_, _, K.src2_id2 f, K.tgt2_id2 f, K.src2_id2 f, K.tgt2_id2 f, e, e⟩

lemma R.sym (p : R K f g) : R K g f := by
  obtain ⟨a,b,u,v,w,x,y,z⟩ := p
  exact ⟨b,a,w,x,u,v,z,y⟩

lemma cancel (a b c d : K.Cell2)
    (ab : K.tgt2 a = K.src2 b) (bc : K.tgt2 b = K.src2 c)
    (cd : K.tgt2 c = K.src2 d)
    (e : K.vcomp b c = K.id2 (K.src2 d)) :
    K.vcomp (K.vcomp a b) (K.vcomp c d) = K.vcomp a d := by
  rw [K.vcomp_assoc _ _ _ ab (by rw [K.src2_vcomp _ _ cd, bc]),
    ← K.vcomp_assoc _ _ _ bc cd, e, K.vcomp_id_left]

lemma R.trans (p : R K f g) (q : R K g h) : R K f h := by
  obtain ⟨a,d,sa,ta,sd,td,ad,da⟩ := p
  obtain ⟨b,c,sb,tb,sc,tc,bc,cb⟩ := q
  have ab := ta.trans sb.symm
  have cd := tc.trans sd.symm
  exact ⟨_, _, (K.src2_vcomp a b ab).trans sa, (K.tgt2_vcomp a b ab).trans tb,
    (K.src2_vcomp c d cd).trans sc, (K.tgt2_vcomp c d cd).trans td,
    (cancel a b c d ab (tb.trans sc.symm) cd (by rw [bc,sd])).trans ad,
    (cancel c d a b cd (td.trans sa.symm) ab (by rw [da,sb])).trans cb⟩

lemma R.hor (p : R K f g) (q : R K h i) (e : K.tgt1 f = K.src1 h) :
    R K (K.comp1 f h) (K.comp1 g i) := by
  obtain ⟨a,b,rfl,rfl,sb,tb,ab,ba⟩ := p
  obtain ⟨c,d,rfl,rfl,sd,td,cd,dc⟩ := q
  have l : K.tgt1 (K.src2 b) = K.src1 (K.src2 d) := by
    rw [sb,sd,← K.glob_tgt,← K.glob_src,e]
  refine ⟨_, K.hcomp b d, K.src2_hcomp a c e, K.tgt2_hcomp a c e,
    by rw [K.src2_hcomp b d l,sb,sd], by rw [K.tgt2_hcomp b d l,tb,td], ?_, ?_⟩
  · rw [← K.interchange _ _ _ _ sb.symm sd.symm e,ab,cd,K.hcomp_id2 _ _ e]
  · rw [← K.interchange _ _ _ _ tb td l,ba,dc,K.hcomp_id2 _ _ (by rw [← K.glob_tgt,← K.glob_src,e])]

lemma fromIso {a : K.Cell2} (p : IsIso2 K a) (s : K.src2 a = f) (t : K.tgt2 a = g) :
    R K f g := by
  subst f g
  obtain ⟨b,x⟩ := p
  exact ⟨a,b,rfl,rfl,x⟩

lemma asIso (p : R K f g) : ∃ a, IsIso2 K a ∧ K.src2 a = f ∧ K.tgt2 a = g := by
  obtain ⟨a,b,rfl,rfl,x⟩ := p
  exact ⟨a,⟨b,x⟩,rfl,rfl⟩

structure PairEq (K : GlobTwoCat) (f g : K.Cell1) : Prop where
  s : K.src1 g = K.tgt1 f
  t : K.tgt1 g = K.src1 f
  l : R K (K.comp1 f g) (K.id1 (K.src1 f))
  r : R K (K.comp1 g f) (K.id1 (K.tgt1 f))

lemma pair (p : IsEquiv1 K f) : ∃ g, PairEq K f g := by
  obtain ⟨g,a,b,s,t,u,v,w,x,y,z⟩ := p
  exact ⟨g,s,t,(fromIso u v w).sym,fromIso x y z⟩

lemma PairEq.eqv (p : PairEq K f g) : IsEquiv1 K f := by
  obtain ⟨a,u,v,w⟩ := asIso p.l.sym
  obtain ⟨b,x,y,z⟩ := asIso p.r
  exact ⟨g,a,b,p.s,p.t,u,v,w,x,y,z⟩

lemma PairEq.rev (p : PairEq K f g) : PairEq K g f :=
  ⟨p.t.symm,p.s.symm,by rw [p.s]; exact p.r,by rw [p.t]; exact p.l⟩

lemma reduce (p : PairEq K f g) (q : PairEq K h i) (e : K.tgt1 f = K.src1 h) :
    R K (K.comp1 (K.comp1 f h) (K.comp1 i g)) (K.id1 (K.src1 f)) := by
  have ig := q.t.trans (e.symm.trans p.s.symm)
  rw [K.comp1_assoc _ _ _ e (by rw [K.src1_comp1 _ _ ig,q.s]),
    ← K.comp1_assoc _ _ _ q.s.symm ig]
  have u := q.l.hor (reflR g) (by rw [K.tgt1_comp1 _ _ q.s.symm,ig])
  rw [← e,← p.s,K.comp1_id_left] at u
  exact ((reflR f).hor u (by rw [K.src1_comp1 _ _ (by rw [K.tgt1_comp1 _ _ q.s.symm,ig]),
    K.src1_comp1 _ _ q.s.symm,e])).trans p.l

lemma combine (p : IsEquiv1 K f) (q : IsEquiv1 K h) (e : K.tgt1 f = K.src1 h) :
    IsEquiv1 K (K.comp1 f h) := by
  obtain ⟨g,P⟩ := pair p
  obtain ⟨i,Q⟩ := pair q
  have ig := Q.t.trans (e.symm.trans P.s.symm)
  apply PairEq.eqv (g := K.comp1 i g)
  constructor
  · rw [K.src1_comp1 _ _ ig,K.tgt1_comp1 _ _ e,Q.s]
  · rw [K.tgt1_comp1 _ _ ig,K.src1_comp1 _ _ e,P.t]
  · rw [K.src1_comp1 _ _ e]; exact reduce P Q e
  · rw [K.tgt1_comp1 _ _ e,← Q.s]; exact reduce Q.rev P.rev ig

lemma ide (A : K.Obj) : IsEquiv1 K (K.id1 A) := by
  apply PairEq.eqv (g := K.id1 A)
  have e := K.comp1_id_left (K.id1 A)
  rw [K.src1_id1] at e
  constructor <;> simp only [K.src1_id1,K.tgt1_id1,e] <;> exact reflR _

lemma backwards (p : IsEquiv1 K f) :
    ∃ g, K.src1 g = K.tgt1 f ∧ K.tgt1 g = K.src1 f ∧ IsEquiv1 K g := by
  obtain ⟨g,P⟩ := pair p
  exact ⟨g,P.s,P.t,P.rev.eqv⟩

variable {X Y Z : WeakBraidedMonTwoCat}

def ident (X : WeakBraidedMonTwoCat) : StrictBraidedMonTwoFunctor X X :=
  ⟨id,id,id,by intros; rfl,by intros; rfl,by intros; rfl,by intros; rfl,
   by intros; rfl,by intros; rfl,by intros; rfl,by intros; rfl,by intros; rfl,
   rfl,by intros; rfl,by intros; rfl,by intros; rfl,by intros; rfl⟩

def chainF (F : StrictBraidedMonTwoFunctor X Y) (G : StrictBraidedMonTwoFunctor Y Z) :
    StrictBraidedMonTwoFunctor X Z where
  mapObj a := G.mapObj (F.mapObj a)
  map1 a := G.map1 (F.map1 a)
  map2 a := G.map2 (F.map2 a)
  map_src1 a := by rw [G.map_src1,F.map_src1]
  map_tgt1 a := by rw [G.map_tgt1,F.map_tgt1]
  map_src2 a := by rw [G.map_src2,F.map_src2]
  map_tgt2 a := by rw [G.map_tgt2,F.map_tgt2]
  map_id1 a := by rw [F.map_id1,G.map_id1]
  map_id2 a := by rw [F.map_id2,G.map_id2]
  map_comp1 a b e := by
    rw [F.map_comp1 _ _ e,G.map_comp1 _ _ (by rw [F.map_tgt1,F.map_src1,e])]
  map_vcomp a b e := by
    rw [F.map_vcomp _ _ e,G.map_vcomp _ _ (by rw [F.map_tgt2,F.map_src2,e])]
  map_hcomp a b e := by
    rw [F.map_hcomp _ _ e,G.map_hcomp _ _ (by rw [F.map_src2,F.map_src2,F.map_tgt1,F.map_src1,e])]
  map_unit := by rw [F.map_unit,G.map_unit]
  map_t0 a b := by rw [F.map_t0,G.map_t0]
  map_t1 a b := by rw [F.map_t1,G.map_t1]
  map_t2 a b := by rw [F.map_t2,G.map_t2]
  map_braid a b := by rw [F.map_braid,G.map_braid]

lemma mapR (F : StrictBraidedMonTwoFunctor X Y) {a b : X.mon.cat.Cell1}
    (p : R X.mon.cat a b) : R Y.mon.cat (F.map1 a) (F.map1 b) := by
  obtain ⟨c,d,rfl,rfl,s,t,u,v⟩ := p
  refine ⟨F.map2 c,F.map2 d,F.map_src2 _,F.map_tgt2 _,?_,?_,?_,?_⟩
  · rw [F.map_src2,s]
  · rw [F.map_tgt2,t]
  · rw [← F.map_vcomp _ _ s.symm,u,F.map_id2]
  · rw [← F.map_vcomp _ _ t,v,F.map_id2]

lemma mapE (F : StrictBraidedMonTwoFunctor X Y) {a : X.mon.cat.Cell1}
    (p : IsEquiv1 X.mon.cat a) : IsEquiv1 Y.mon.cat (F.map1 a) := by
  obtain ⟨b,P⟩ := pair p
  apply PairEq.eqv (g := F.map1 b)
  constructor
  · rw [F.map_src1,F.map_tgt1,P.s]
  · rw [F.map_src1,F.map_tgt1,P.t]
  · rw [← F.map_comp1 _ _ P.s.symm,F.map_src1,← F.map_id1]; exact mapR F P.l
  · rw [← F.map_comp1 _ _ P.t,F.map_tgt1,← F.map_id1]; exact mapR F P.r

def same (X : WeakBraidedMonTwoCat) : BraidedMonTwoEquiv X X :=
  ⟨ident X,ident X,X.mon.cat.id1,X.mon.cat.src1_id1,X.mon.cat.tgt1_id1,ide,
    X.mon.cat.id1,X.mon.cat.src1_id1,X.mon.cat.tgt1_id1,ide⟩

lemma flipE (E : BraidedMonTwoEquiv X Y) : Nonempty (BraidedMonTwoEquiv Y X) := by
  choose u s t p using fun a => backwards (E.counitObj_equiv a)
  choose v l r q using fun a => backwards (E.unitObj_equiv a)
  exact ⟨⟨E.invFun,E.toFun,u,fun a => (s a).trans (E.tgt_counitObj a),
    fun a => (t a).trans (E.src_counitObj a),p,v,fun a => (l a).trans (E.tgt_unitObj a),
    fun a => (r a).trans (E.src_unitObj a),q⟩⟩

def chain (E : BraidedMonTwoEquiv X Y) (D : BraidedMonTwoEquiv Y Z) :
    BraidedMonTwoEquiv X Z := by
  have u (a) : X.mon.cat.tgt1 (E.unitObj a) =
      X.mon.cat.src1 (E.invFun.map1 (D.unitObj (E.toFun.mapObj a))) := by
    rw [E.tgt_unitObj,E.invFun.map_src1,D.src_unitObj]
  have v (a) : Z.mon.cat.tgt1 (D.toFun.map1 (E.counitObj (D.invFun.mapObj a))) =
      Z.mon.cat.src1 (D.counitObj a) := by
    rw [D.toFun.map_tgt1,E.tgt_counitObj,D.src_counitObj]
  refine ⟨chainF E.toFun D.toFun,chainF D.invFun E.invFun,
    fun a => X.mon.cat.comp1 _ _,?_,?_,
    fun a => combine (E.unitObj_equiv a) (mapE E.invFun (D.unitObj_equiv _)) (u a),
    fun a => Z.mon.cat.comp1 _ _,?_,?_,
    fun a => combine (mapE D.toFun (E.counitObj_equiv _)) (D.counitObj_equiv a) (v a)⟩
  · intro a; rw [X.mon.cat.src1_comp1 _ _ (u a),E.src_unitObj]
  · intro a; rw [X.mon.cat.tgt1_comp1 _ _ (u a),E.invFun.map_tgt1,D.tgt_unitObj]; rfl
  · intro a; rw [Z.mon.cat.src1_comp1 _ _ (v a),D.toFun.map_src1,E.src_counitObj]; rfl
  · intro a; rw [Z.mon.cat.tgt1_comp1 _ _ (v a),D.tgt_counitObj]

lemma swapX (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def base : GlobTwoCat where
  Obj := Bool
  Cell1 := Bool × Bool
  Cell2 := (Bool × Bool) × Bool
  src1 := Prod.fst
  tgt1 := Prod.fst
  src2 := Prod.fst
  tgt2 := Prod.fst
  glob_src _ := rfl
  glob_tgt _ := rfl
  id1 a := (a,false)
  src1_id1 _ := rfl
  tgt1_id1 _ := rfl
  comp1 f g := (f.1,f.2 ^^ g.2)
  src1_comp1 _ _ _ := rfl
  tgt1_comp1 _ _ e := e
  comp1_id_left f := by simp
  comp1_id_right f := by simp
  comp1_assoc _ _ _ _ _ := by simp
  id2 f := (f,false)
  src2_id2 _ := rfl
  tgt2_id2 _ := rfl
  vcomp a b := (a.1,a.2 ^^ b.2)
  src2_vcomp _ _ _ := rfl
  tgt2_vcomp _ _ e := e
  vcomp_id_left _ := by simp
  vcomp_id_right _ := by simp
  vcomp_assoc _ _ _ _ _ := by simp
  hcomp a b := ((a.1.1,a.1.2 ^^ b.1.2),a.2 ^^ b.2)
  src2_hcomp _ _ _ := rfl
  tgt2_hcomp _ _ _ := rfl
  hcomp_id2 _ _ _ := rfl
  interchange _ _ _ _ _ _ _ := Prod.ext rfl (swapX _ _ _ _)

def tensor : StrictMonTwoCat where
  cat := base
  unit := false
  t0 a b := a ^^ b
  t0_assoc := Bool.xor_assoc
  t0_unit_left a := by cases a <;> rfl
  t0_unit_right a := by cases a <;> rfl
  t1 f g := (f.1 ^^ g.1,f.2 ^^ g.2)
  src1_t1 _ _ := rfl
  tgt1_t1 _ _ := rfl
  t1_id1 _ _ := rfl
  t1_comp1 _ _ _ _ _ _ := Prod.ext rfl (swapX _ _ _ _)
  t1_assoc _ _ _ := Prod.ext (Bool.xor_assoc _ _ _) (Bool.xor_assoc _ _ _)
  t1_unit_left f := by simp [base]; rfl
  t1_unit_right f := by simp [base]; rfl
  t2 a b := ((a.1.1 ^^ b.1.1,a.1.2 ^^ b.1.2),a.2 ^^ b.2)
  src2_t2 _ _ := rfl
  tgt2_t2 _ _ := rfl
  t2_id2 _ _ := rfl
  t2_vcomp _ _ _ _ _ _ := Prod.ext rfl (swapX _ _ _ _)
  t2_hcomp _ _ _ _ _ _ := Prod.ext (Prod.ext rfl (swapX _ _ _ _)) (swapX _ _ _ _)

lemma loopIso (a : base.Cell2) : IsIso2 base a := by
  exact ⟨a,rfl,rfl,by simp [base],by simp [base]⟩

def model : CransDoublyDegenerate4Tas where
  mon := tensor
  braid a b := (a ^^ b,a && b)
  src1_braid _ _ := rfl
  tgt1_braid a b := Bool.xor_comm a b
  braid_equiv a b := by
    apply PairEq.eqv (g := (a ^^ b,a && b))
    constructor
    · rfl
    · rfl
    · simp [tensor,base,R]
    · simp [tensor,base,R]
  braidNat f g := ((f.1 ^^ g.1,(f.2 ^^ g.2) ^^ (f.1 && g.1)),false)
  src2_braidNat _ _ := rfl
  tgt2_braidNat f g := Prod.ext rfl (by
    change ((f.2 ^^ g.2) ^^ (f.1 && g.1)) = ((f.1 && g.1) ^^ (g.2 ^^ f.2))
    rw [Bool.xor_comm f.2, Bool.xor_comm])
  braidNat_iso _ _ := loopIso _
  braid_unit_left a := by cases a <;> rfl
  braid_unit_right a := by cases a <;> rfl
  braid_hexL a b c := by cases a <;> cases b <;> cases c <;> rfl
  braid_hexR a b c := by cases a <;> cases b <;> cases c <;> rfl

def twist : WeakBraidedMonTwoCat where
  __ := model.toWeak
  unitL a := ((a,false),true)
  src2_unitL a := by cases a <;> rfl
  tgt2_unitL _ := rfl
  unitL_iso _ := loopIso _

lemma discrete (d : IsLocallyDiscrete K) {a : K.Cell2}
    (s : K.src2 a = f) (t : K.tgt2 a = g) : f = g := by
  rw [← t, d a, K.tgt2_id2,s]

def strict (d : IsLocallyDiscrete X.mon.cat) : CransDoublyDegenerate4Tas where
  mon := X.mon
  braid := X.braid
  src1_braid := X.src1_braid
  tgt1_braid := X.tgt1_braid
  braid_equiv := X.braid_equiv
  braidNat := X.braidNat
  src2_braidNat := X.src2_braidNat
  tgt2_braidNat := X.tgt2_braidNat
  braidNat_iso := X.braidNat_iso
  braid_unit_left a := discrete d (X.src2_unitL a) (X.tgt2_unitL a)
  braid_unit_right a := discrete d (X.src2_unitR a) (X.tgt2_unitR a)
  braid_hexL a b c := discrete d (X.src2_hexL a b c) (X.tgt2_hexL a b c)
  braid_hexR a b c := discrete d (X.src2_hexR a b c) (X.tgt2_hexR a b c)

def strictIso (d : IsLocallyDiscrete X.mon.cat) : StrictBraidedMonTwoIso X (strict d).toWeak where
  toFun := by refine ⟨id,id,id,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl,?_,?_,?_,?_⟩ <;> intros <;> rfl
  invFun := by refine ⟨id,id,id,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl,?_,?_,?_,?_⟩ <;> intros <;> rfl
  left_inv_obj _ := rfl
  right_inv_obj _ := rfl
  left_inv_1 _ := rfl
  right_inv_1 _ := rfl
  left_inv_2 _ := rfl
  right_inv_2 _ := rfl
  map_hexL a b c := (d _).trans (congrArg X.mon.cat.id2 (X.src2_hexL a b c))
  map_hexR a b c := (d _).trans (congrArg X.mon.cat.id2 (X.src2_hexR a b c))
  map_unitL a := (d _).trans (congrArg X.mon.cat.id2 (X.src2_unitL a))
  map_unitR a := (d _).trans (congrArg X.mon.cat.id2 (X.src2_unitR a))

lemma reflectId (E : StrictBraidedMonTwoIso X Y) {a : X.mon.cat.Cell2}
    {b : Y.mon.cat.Cell1} (e : E.toFun.map2 a = Y.mon.cat.id2 b) :
    a = X.mon.cat.id2 (X.mon.cat.src2 a) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse E.invFun.map2 E.toFun.map2
    from E.left_inv_2)
  rw [E.toFun.map_id2,← E.toFun.map_src2,e,Y.mon.cat.src2_id2]

lemma obstruction (X : WeakBraidedMonTwoCat)
    (p : (∃ A B C, X.hexL A B C ≠ X.mon.cat.id2 (X.mon.cat.src2 (X.hexL A B C))) ∨
       (∃ A, X.unitL A ≠ X.mon.cat.id2 (X.mon.cat.src2 (X.unitL A)))) :
    ¬ ∃ T : CransDoublyDegenerate4Tas, Nonempty (StrictBraidedMonTwoIso X T.toWeak) := by
  rintro ⟨T,⟨E⟩⟩
  rcases p with ⟨a,b,c,h⟩ | ⟨a,h⟩
  · exact h (reflectId E (b := T.braid (T.mon.t0 (E.toFun.mapObj a) (E.toFun.mapObj b))
      (E.toFun.mapObj c)) (E.map_hexL a b c))
  · exact h (reflectId E (b := T.braid T.mon.unit (E.toFun.mapObj a)) (E.map_unitL a))

end OMA.Aux_mo_513751
open OMA.Aux_mo_513751

theorem OMA.solution : type_of% @OMA.S_mo_513751.main := by
  refine ⟨?_,⟨fun X => ⟨same X⟩,?_,?_,?_⟩,obstruction,?_,?_⟩
  · intro T A B C
    refine ⟨_, T.braidNat_iso (T.mon.cat.id1 A) (T.braid B C),?_,?_⟩
    · rw [T.src2_braidNat,T.mon.cat.tgt1_id1,T.tgt1_braid,T.braid_hexR]
    · rw [T.tgt2_braidNat,T.mon.cat.src1_id1,T.src1_braid,T.braid_hexR,
        T.mon.cat.comp1_assoc]
      · simp only [T.mon.tgt1_t1,T.mon.src1_t1,T.tgt1_braid,T.src1_braid,
          T.mon.cat.src1_id1,T.mon.cat.tgt1_id1,T.mon.t0_assoc]
      · simp only [T.mon.tgt1_t1,T.mon.src1_t1,T.tgt1_braid,T.src1_braid,
          T.mon.cat.src1_id1,T.mon.cat.tgt1_id1,T.mon.t0_assoc]
  · rintro X Y ⟨E⟩; exact flipE E
  · rintro X Y Z ⟨E⟩ ⟨D⟩; exact ⟨chain E D⟩
  · intro X d
    let E := strictIso d
    exact ⟨strict d,⟨E⟩,⟨⟨E.toFun,E.invFun,X.mon.cat.id1,X.mon.cat.src1_id1,
      X.mon.cat.tgt1_id1,ide,X.mon.cat.id1,X.mon.cat.src1_id1,X.mon.cat.tgt1_id1,ide⟩⟩⟩
  · have h : twist.unitL false ≠ twist.mon.cat.id2 (twist.mon.cat.src2 (twist.unitL false)) :=
      fun e => Bool.noConfusion (show true = false from congrArg Prod.snd e)
    exact ⟨twist,⟨_,h⟩,obstruction twist (.inr ⟨false,h⟩)⟩
  · exact ⟨model,⟨true,true,fun e => Bool.noConfusion (show true = false from congrArg Prod.snd e)⟩,
      ⟨((false,false),true),fun e => Bool.noConfusion (show true = false from congrArg Prod.snd e)⟩⟩
