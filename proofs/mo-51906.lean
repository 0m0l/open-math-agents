import OMAStatements.S_mo_51906
import Mathlib

-- Problem: mo-51906
-- Upstream: https://mathoverflow.net/questions/51906
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_51906
namespace OMA.Aux_mo_51906

structure V where
  k : ℤ
  x : ℤ
  y : ℤ
  w : ℤ
  z : ℤ
 
lemma V.ext {a b : V} (h : a.k = b.k) (i : a.x = b.x) (j : a.y = b.y) (l : a.w = b.w) (m : a.z = b.z) : a = b := by cases a; cases b; simp_all

abbrev M : RMod ℤ where
  carrier := V
  zero := ⟨0,0,0,0,0⟩
  add a b := ⟨a.k+b.k,a.x+b.x,a.y+b.y,a.w+b.w,a.z+b.z⟩
  neg a := ⟨-a.k,-a.x,-a.y,-a.w,-a.z⟩
  smul r a := ⟨r*a.k,r*a.x,r*a.y,r*a.w,r*a.z⟩
  add_assoc := by intros; apply V.ext <;> dsimp <;> ring
  add_comm := by intros; apply V.ext <;> dsimp <;> ring
  zero_add := by intros; apply V.ext <;> simp
  add_zero := by intros; apply V.ext <;> simp
  add_neg_cancel := by intros; apply V.ext <;> simp
  smul_add := by intros; apply V.ext <;> dsimp <;> ring
  add_smul := by intros; apply V.ext <;> dsimp <;> ring
  mul_smul := by intros; apply V.ext <;> dsimp <;> ring
  one_smul := by intros; apply V.ext <;> simp

def prodV (a b : V) : V :=
  ⟨a.k*b.k,a.k*b.x+a.x*b.k,a.k*b.y+a.y*b.k,
   a.k*b.w+a.w*b.k+a.x*b.y+a.y*b.x,a.k*b.z+a.z*b.k⟩

abbrev A : CAlg ℤ where
  toMod := M
  one := (⟨1,0,0,0,0⟩ : V)
  mul := prodV
  mul_assoc := by intros; apply V.ext <;> dsimp [prodV] <;> ring
  mul_comm := by intros; apply V.ext <;> dsimp [prodV] <;> ring
  one_mul := by intros; apply V.ext <;> simp [prodV]
  left_distrib := by intros; apply V.ext <;> dsimp [M,prodV] <;> ring
  smul_mul_assoc := by intros; apply V.ext <;> dsimp [M,prodV] <;> ring

def D (a : V) : V := ⟨0,a.x,0,a.w,a.z⟩
def E (a : V) : V := ⟨0,0,a.y,a.w,a.z⟩

lemma derD : IsAlgDer A D := by
  refine ⟨⟨?_,?_⟩,?_⟩ <;> intros <;> apply V.ext <;> simp [D,prodV] <;> ring

lemma derE : IsAlgDer A E := by
  refine ⟨⟨?_,?_⟩,?_⟩ <;> intros <;> apply V.ext <;> simp [E,prodV] <;> ring

lemma eigen {F} (h : IsAlgDer A F) (p q : ℕ) (a b : V)
    (ha : F a = M.smul p a) (hb : F b = M.smul q b) :
    F (A.mul a b) = M.smul (↑(p+q : ℕ)) (A.mul a b) := by
  rw [h.2, ha, hb, A.smul_mul_assoc, A.mul_comm a (M.smul q b), A.smul_mul_assoc,
    A.mul_comm b a, Nat.cast_add]
  exact (M.add_smul _ _ _).symm

abbrev G : BigradedAlg ℤ where
  alg := A
  E1 := D
  E2 := E
  H p q a := D a = M.smul p a ∧ E a = M.smul q a
  E1_der := derD
  E2_der := derE
  E1_E2_comm _ := rfl
  H_zero := by intros; constructor <;> simp [D,E]
  H_add := by
    rintro p q a b ⟨ha,hb⟩ ⟨hc,hd⟩
    constructor
    · rw [derD.1.1,ha,hc,M.smul_add]
    · rw [derE.1.1,hb,hd,M.smul_add]
  H_neg := by
    rintro p q a ⟨ha,hb⟩
    simp [D,E,mul_neg] at ha hb ⊢
    grind
  H_smul := by
    rintro p q r a ⟨ha,hb⟩
    constructor
    · rw [derD.1.2,ha,← M.mul_smul,mul_comm,M.mul_smul]
    · rw [derE.1.2,hb,← M.mul_smul,mul_comm,M.mul_smul]
  H_one := by simp [D,E]
  H_mul := fun p q i j a b ha hb =>
    ⟨eigen derD p i a b ha.1 hb.1,eigen derE q j a b ha.2 hb.2⟩
  H_E1 := fun _ _ _ h => h.1
  H_E2 := fun _ _ _ h => h.2

lemma core : IsCoreProj G intMod V.z := by
  refine ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩,?_⟩
  intro a ha
  constructor
  · intro hz
    refine ⟨[((⟨0,a.w,0,0,0⟩ : V),(⟨0,0,1,0,0⟩ : V))],?_,?_⟩
    · simp [D,E]
    · change a.z = 0 at hz
      simp [D,E] at ha
      apply V.ext <;> simp [modSum,G,A,M,prodV] <;> grind
  · rintro ⟨l,hl,rfl⟩
    clear ha
    induction l with
    | nil => rfl
    | cons p l ih =>
      have hp := hl p (by simp)
      have ht := ih (fun q h => hl q (by simp [h]))
      change V.z (prodV p.1 p.2) + _ = (0 : ℤ)
      change _ = (0 : ℤ) at ht
      rw [ht,add_zero]
      simp [G,A,M,D,E] at hp
      simp [prodV]
      grind

def sec (t n : ℤ) : V := ⟨0,0,0,t*n,n⟩
lemma splitSec (t : ℤ) : IsCoreSection G intMod V.z (sec t) := by
  refine ⟨⟨?_,?_⟩,?_,fun _ => rfl⟩
  · intro a b
    simp [G,A,M,intMod,sec]
    exact Int.mul_add _ _ _
  · intro r a
    simp [G,A,M,intMod,sec]
    exact mul_left_comm t r (a : ℤ)
  · intro n
    simp [D,E,sec]
    rw [Int.one_mul (n : ℤ)]

variable {R : Type} [CommRing R]

lemma shuffle (N : RMod R) (a b c d : N.carrier) :
    N.add (N.add a b) (N.add c d) = N.add (N.add a c) (N.add b d) := by
  rw [N.add_assoc,N.add_assoc a c,← N.add_assoc b,N.add_comm b c,N.add_assoc]

lemma idem (N : RMod R) {a : N.carrier} (h : a = N.add a a) : a = N.zero := by
  have e := congrArg (fun x => N.add x (N.neg a)) h
  rw [N.add_assoc,N.add_neg_cancel,N.add_zero] at e
  exact e.symm

lemma sz (N : RMod R) (r : R) : N.smul r N.zero = N.zero :=
  idem N (by simpa only [N.zero_add] using N.smul_add r N.zero N.zero)

lemma lz {N P : RMod R} {f} (h : IsRLinear N P f) : f N.zero = P.zero :=
  idem P (by simpa only [N.zero_add] using h.1 N.zero N.zero)

lemma hom (B : BigradedAlg R) {a} (h : Decomp11 B a) : B.H 1 1 a := by
  obtain ⟨l,hl,rfl⟩ := h
  induction l with
  | nil => exact B.H_zero 1 1
  | cons p l ih =>
    have hp := hl p (by simp)
    exact B.H_add 1 1 _ _ (B.H_mul 1 0 0 1 _ _ hp.1 hp.2)
      (ih fun q hq => hl q (by simp [hq]))

end OMA.Aux_mo_51906
open OMA.Aux_mo_51906

theorem OMA.solution : type_of% @OMA.S_mo_51906.main := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro R _ B C π hp
    refine ⟨?_,?_,?_,?_⟩
    · intro x y hx hy
      apply (hp.2 _ (B.H_add 1 1 _ _ (hom B hx) (hom B hy))).mp
      rw [hp.1.1,(hp.2 x (hom B hx)).mpr hx,(hp.2 y (hom B hy)).mpr hy,C.zero_add]
    · intro r x hx
      apply (hp.2 _ (B.H_smul 1 1 r _ (hom B hx))).mp
      rw [hp.1.2,(hp.2 x (hom B hx)).mpr hx,sz]
    · intro s t hs ht c
      have hh := B.H_add 1 1 _ _ (ht.2.1 c) (B.H_neg 1 1 _ (hs.2.1 c))
      refine ⟨hh,(hp.2 _ hh).mp ?_⟩
      rw [hp.1.1,ht.2.2]
      have e := hp.1.1 (s c) (B.alg.toMod.neg (s c))
      rw [B.alg.toMod.add_neg_cancel,lz hp.1,hs.2.2] at e
      exact e.symm
    · intro s d hs hd hh
      refine ⟨⟨?_,?_⟩,fun c => B.H_add _ _ _ _ (hs.2.1 c) (hh c).1,?_⟩
      · intro x y
        dsimp only
        rw [hs.1.1,hd.1,shuffle]
      · intro r x
        dsimp only
        rw [hs.1.2,hd.2,B.alg.toMod.smul_add]
      · intro c
        rw [hp.1.1,hs.2.2,(hp.2 _ (hh c).1).mpr (hh c).2,C.add_zero]
  · intro R _ A B C
    constructor
    · intro x y z w _ _ _ _
      simp only [hAdd,vAdd,Prod.mk.injEq,true_and]
      exact shuffle C _ _ _ _
    · intro t s x
      simp only [biScale,hSmul,vSmul,← C.mul_smul,mul_comm s t,and_self]
  · intro R _ A B C P Q T f g F
    constructor
    · rintro ⟨hf,hg,hv,va,vs,_,ha,hs⟩
      refine ⟨⟨f,g,fun c => (F (A.zero,B.zero,c)).2.2,
        fun a b => (F (a,b,C.zero)).2.2,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,
        ⟨?_,?_,?_,?_⟩⟩,rfl,rfl,?_⟩
      · intro a b
        simpa only [hAdd,hf] using congrArg (fun x => x.1) (ha (a,B.zero,C.zero) (b,B.zero,C.zero) rfl)
      · intro r a
        simpa only [hSmul,hf] using congrArg (fun x => x.1) (hs r (a,B.zero,C.zero))
      · intro a b
        simpa only [vAdd,hg] using congrArg (fun x => x.2.1) (va (A.zero,a,C.zero) (A.zero,b,C.zero) rfl)
      · intro r a
        simpa only [vSmul,hg] using congrArg (fun x => x.2.1) (vs r (A.zero,a,C.zero))
      · intro c d
        simpa only [vAdd,B.zero_add] using congrArg (fun x => x.2.2) (va (A.zero,B.zero,c) (A.zero,B.zero,d) rfl)
      · intro r c
        simpa only [vSmul,sz] using congrArg (fun x => x.2.2) (vs r (A.zero,B.zero,c))
      · intro a d b
        simpa only [hAdd,C.zero_add] using congrArg (fun x => x.2.2) (ha (a,b,C.zero) (d,b,C.zero) rfl)
      · intro r a b
        simpa only [hSmul,sz] using congrArg (fun x => x.2.2) (hs r (a,b,C.zero))
      · intro a b d
        simpa only [vAdd,C.zero_add] using congrArg (fun x => x.2.2) (va (a,b,C.zero) (a,d,C.zero) rfl)
      · intro r a b
        simpa only [vSmul,sz] using congrArg (fun x => x.2.2) (vs r (a,b,C.zero))
      · rintro ⟨a,b,c⟩
        refine Prod.ext (hf _) (Prod.ext (hg _) ?_)
        have u := congrArg (fun x => x.2.2) (va (a,B.zero,c) (a,b,C.zero) rfl)
        have v := congrArg (fun x => x.2.2) (ha (A.zero,B.zero,c) (a,B.zero,C.zero) rfl)
        have w := congrArg (fun x => x.2.2) (hv a)
        simp only [vZero] at w
        simp only [hAdd,A.zero_add,C.add_zero,w,T.add_zero] at v
        simp only [vAdd,B.zero_add,C.add_zero,v] at u
        exact u
    · rintro ⟨d,rfl,rfl,h⟩
      have l (b) : d.twist A.zero b = T.zero :=
        idem T (by simpa only [A.zero_add] using d.twist_bilin.1 A.zero A.zero b)
      have k (a) : d.twist a B.zero = T.zero :=
        idem T (by simpa only [B.zero_add] using d.twist_bilin.2.2.1 a B.zero B.zero)
      refine ⟨fun x => by rw [h]; rfl,fun x => by rw [h]; rfl,?_,?_,?_,?_,?_,?_⟩
      · intro a
        simp only [h,vZero,evalDVBMorph,lz d.fB_lin,lz d.fC_lin,k,T.zero_add]
      · intro x y he
        simp only [h,vAdd,evalDVBMorph,d.fB_lin.1,d.fC_lin.1,d.twist_bilin.2.2.1,he]
        exact congrArg (fun c => (d.fA y.1,Q.add (d.fB x.2.1) (d.fB y.2.1),c))
          (shuffle T _ _ _ _)
      · intro r x
        simp only [h,vSmul,evalDVBMorph,d.fB_lin.2,d.fC_lin.2,d.twist_bilin.2.2.2,T.smul_add]
      · intro b
        simp only [h,hZero,evalDVBMorph,lz d.fA_lin,lz d.fC_lin,l,T.zero_add]
      · intro x y he
        simp only [h,hAdd,evalDVBMorph,d.fA_lin.1,d.fC_lin.1,d.twist_bilin.1,he]
        exact congrArg (fun c => (P.add (d.fA x.1) (d.fA y.1),d.fB y.2.1,c))
          (shuffle T _ _ _ _)
      · intro r x
        simp only [h,hSmul,evalDVBMorph,d.fA_lin.2,d.fC_lin.2,d.twist_bilin.2.1,T.smul_add]
  · intro R _ A B C P Q T X Y Z f g x
    simp only [evalDVBMorph,compDVBMorph,g.fC_lin.1,Z.add_assoc]
  · refine ⟨G,V.z,sec 0,sec 1,core,splitSec 0,splitSec 1,?_,?_⟩
    · intro he
      have e := congrArg V.w he
      norm_num [sec] at e
    · apply (core.2 _ (G.H_add 1 1 _ _ ((splitSec 1).2.1 (1 : ℤ))
        (G.H_neg 1 1 _ ((splitSec 0).2.1 (1 : ℤ))))).mp
      rfl
  · intro R _ A B C p q r _ _ hr _ _ _ d fa fb fc ft x ha hb hc
    simp only [evalDVBMorph,fa,fb,hr.1,fc,ft,ha,hb,hc,and_self]

