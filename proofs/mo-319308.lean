import OMAStatements.S_mo_319308
import Mathlib

-- Problem: mo-319308
-- Upstream: https://mathoverflow.net/questions/319308
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_319308
namespace OMA.Aux_mo_319308

instance (S : CDGA) : Zero S.carrier := ⟨S.zero⟩
instance (S : CDGA) : Add S.carrier := ⟨S.add⟩
instance (S : CDGA) : Neg S.carrier := ⟨S.neg⟩
instance (S : CDGA) : AddCommGroup S.carrier where
  add := S.add
  zero := S.zero
  neg := S.neg
  add_assoc := S.add_assoc
  add_comm := S.add_comm
  zero_add := S.zero_add
  add_zero := S.add_zero
  neg_add_cancel := S.neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

variable {S : CDGA}
instance (M : DGModule S) : Zero M.carrier := ⟨M.zero⟩
instance (M : DGModule S) : Add M.carrier := ⟨M.add⟩
instance (M : DGModule S) : Neg M.carrier := ⟨M.neg⟩
instance (M : DGModule S) : AddCommGroup M.carrier where
  add := M.add
  zero := M.zero
  neg := M.neg
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  zero_add := M.zero_add
  add_zero := M.add_zero
  neg_add_cancel := M.neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

def linear {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B)
    (h : ∀ x y, f (x+y) = f x + f y) : A →+ B where
  toFun := f
  map_add' := h
  map_zero' := by simpa using (h 0 0).symm

lemma functorial (M N : DGModule S) (f : DGModHom M N) (n : Nat) :
    (∀ x, IsModCocycle M n x → IsModCocycle N n (f.toFun x)) ∧
    (∀ x, IsModCoboundary M n x → IsModCoboundary N n (f.toFun x)) ∧
    (∀ x y, ModCohomologous M n x y → ModCohomologous N n (f.toFun x) (f.toFun y)) := by
  have z : f.toFun M.zero = N.zero := map_zero (linear f.toFun f.map_add)
  have c : ∀ x, IsModCocycle M n x → IsModCocycle N n (f.toFun x) := by
    rintro x ⟨h,d⟩
    exact ⟨f.map_homog _ _ h, by rw [← f.map_d,d,z]⟩
  have b : ∀ x, IsModCoboundary M n x → IsModCoboundary N n (f.toFun x) := by
    rintro x ⟨h,t⟩
    refine ⟨f.map_homog _ _ h, ?_⟩
    rcases t with ⟨rfl,rfl⟩ | ⟨k,rfl,y,g,rfl⟩
    · exact .inl ⟨rfl,z⟩
    · exact .inr ⟨k,rfl,_,f.map_homog _ _ g,(f.map_d y).symm⟩
  refine ⟨c,b,?_⟩
  rintro x y ⟨u,v,w⟩
  have neg : f.toFun (M.neg y) = N.neg (f.toFun y) := map_neg (linear f.toFun f.map_add) y
  have t := b _ w
  rw [f.map_add,neg] at t
  exact ⟨c _ u,c _ v,t⟩

lemma mz (S : CDGA) (a : S.carrier) : S.mul a S.zero = S.zero :=
  map_zero (linear _ (S.left_distrib a))
lemma zm (S : CDGA) (a : S.carrier) : S.mul S.zero a = S.zero :=
  map_zero (linear (fun b => S.mul b a) (fun x y => S.right_distrib x y a))
lemma dz (S : CDGA) : S.d S.zero = S.zero := map_zero (linear _ S.d_add)
lemma d1 (S : CDGA) : S.d S.one = S.zero := by
  have h := S.leibniz S.one S.one
  rw [S.one_mul,S.mul_one,S.eps_one,S.one_mul] at h
  exact add_left_cancel (show S.d S.one + S.d S.one = S.d S.one + 0 from
    h.symm.trans (S.add_zero _).symm)


def B (M : DGModule S) (n : Nat) (x : M.carrier) :=
  x = M.zero ∨ ∃ k, n = k+1 ∧ ∃ y, M.IsHomog k y ∧ M.d y = x

lemma action (M : DGModule S) (p q : Nat) (a b : S.carrier) (x y : M.carrier)
    (u : CDGACohomologous S p a b) (v : ModCohomologous M q x y) :
    ModCohomologous M (p+q) (M.smul a x) (M.smul b y) := by
  have zs (t : M.carrier) : M.smul S.zero t = M.zero :=
    map_zero (linear (fun r => M.smul r t) (fun r s => M.add_smul r s t))
  have sz (r : S.carrier) : M.smul r M.zero = M.zero :=
    map_zero (linear _ (M.smul_add r))
  have cyc (r t) (h : IsCDGACocycle S p r) (g : IsModCocycle M q t) :
      IsModCocycle M (p+q) (M.smul r t) :=
    ⟨M.smul_homog _ _ _ _ h.1 g.1, by rw [M.leibniz,h.2,g.2,zs,sz,M.zero_add]⟩
  have c := cyc _ _ u.1 v.1
  have e := cyc _ _ u.2.1 v.2.1
  refine ⟨c,e,M.add_homog _ _ _ c.1 (M.neg_homog _ _ e.1),?_⟩
  have l : B M (p+q) (M.smul (S.add a (S.neg b)) x) := by
    rcases u.2.2.2 with ⟨_,h⟩ | ⟨k,h,r,g,d⟩
    · exact .inl (by rw [h,zs])
    · exact .inr ⟨k+q,by omega,_,M.smul_homog _ _ _ _ g v.1.1,
        by rw [M.leibniz,d,v.1.2,sz,M.add_zero]⟩
  have r : B M (p+q) (M.smul b (M.add x (M.neg y))) := by
    rcases v.2.2.2 with ⟨_,h⟩ | ⟨k,h,t,g,d⟩
    · exact .inl (by rw [h,sz])
    · have hb : S.IsHomog p (S.eps b) := by
        by_cases hp : p % 2 = 0
        · rw [S.eps_homog_even _ _ hp u.2.1.1]
          exact u.2.1.1
        rw [S.eps_homog_odd p _ (by omega) u.2.1.1]
        exact S.neg_homog _ _ u.2.1.1
      refine .inr ⟨p+k,by omega,_,M.smul_homog _ _ _ _ hb g,?_⟩
      have nz : S.neg S.zero = S.zero := neg_zero
      rw [M.leibniz,S.d_eps,u.2.1.2,S.eps_zero,nz,zs,M.zero_add,S.eps_invol,d]
  have en : M.smul (S.neg b) x = M.neg (M.smul b x) :=
    map_neg (linear (fun a => M.smul a x) (fun a b => M.add_smul a b x)) b
  have ey : M.smul b (M.neg y) = M.neg (M.smul b y) :=
    map_neg (linear _ (M.smul_add b)) y
  have eq : M.add (M.smul a x) (M.neg (M.smul b y)) =
      M.add (M.smul (S.add a (S.neg b)) x) (M.smul b (M.add x (M.neg y))) := by
    rw [M.add_smul,M.smul_add,en,ey,M.add_assoc,← M.add_assoc (M.neg _),
      M.neg_add_cancel,M.zero_add]
  rw [eq]
  rcases l with l | ⟨i,hi,s,hs,ds⟩ <;> rcases r with r | ⟨j,hj,t,ht,dt⟩
  · rw [l,r,M.zero_add]
    cases h : p+q with
    | zero => exact .inl ⟨rfl,rfl⟩
    | succ k => exact .inr ⟨k,rfl,_,M.zero_homog k,map_zero (linear _ M.d_add)⟩
  · rw [l,M.zero_add]
    exact .inr ⟨j,hj,t,ht,dt⟩
  · rw [r,M.add_zero]
    exact .inr ⟨i,hi,s,hs,ds⟩
  · obtain rfl : i = j := by omega
    exact .inr ⟨i,hi,_,M.add_homog _ _ _ hs ht,by rw [M.d_add,ds,dt]⟩


lemma sq (e : S.carrier) :
    (∀ x, twistedS1Diff S e (twistedS1Diff S e x) = (S.zero,S.zero)) ↔ S.d e = S.zero := by
  constructor
  · intro h
    simpa only [twistedS1Diff,dz,d1,S.eps_one,S.one_mul,S.zero_add,S.eps_zero,
      zm,S.add_zero] using congrArg Prod.fst (h (S.zero,S.one))
  · intro h x
    have neg (a : S.carrier) : S.mul (S.neg a) e = S.neg (S.mul a e) :=
      map_neg (linear (fun b => S.mul b e) (fun b c => S.right_distrib b c e)) a
    simp only [twistedS1Diff,S.d_add,S.d_sq,S.leibniz,S.d_eps,h,mz,S.add_zero,
      S.zero_add,neg,S.neg_add_cancel]

def bundle (e : S.carrier) (he : S.IsHomog 2 e) (de : S.d e = S.zero) : DGModule S where
  carrier := S.carrier × S.carrier
  zero := (S.zero,S.zero)
  add x y := (S.add x.1 y.1,S.add x.2 y.2)
  neg x := (S.neg x.1,S.neg x.2)
  smul a x := (S.mul a x.1,S.mul a x.2)
  d := twistedS1Diff S e
  IsHomog := twistedS1Homog S
  add_assoc := by intros; simp only [S.add_assoc]
  zero_add := by intros; simp only [S.zero_add]
  add_zero := by intros; simp only [S.add_zero]
  add_comm := by intros; simp only [S.add_comm]
  neg_add_cancel := by intros; simp only [S.neg_add_cancel]
  smul_add := by intros; simp only [S.left_distrib]
  add_smul := by intros; simp only [S.right_distrib]
  mul_smul := by intros; simp only [S.mul_assoc]
  one_smul := by intros; simp only [S.one_mul]
  d_add := by
    intro x y
    simp only [twistedS1Diff,S.d_add,S.eps_add,S.right_distrib,S.add_assoc]
    rw [← S.add_assoc (S.d y.1),S.add_comm (S.d y.1),S.add_assoc]
  d_sq := (sq e).mpr de
  leibniz := by
    intros
    simp only [twistedS1Diff,S.leibniz,S.eps_mul,S.mul_assoc,S.left_distrib,S.add_assoc]
  zero_homog := by
    intro n
    refine ⟨S.zero_homog _,?_⟩
    cases n with
    | zero => exact .inl ⟨rfl,rfl⟩
    | succ k => exact .inr ⟨k,rfl,S.zero_homog _⟩
  add_homog := by
    rintro n x y ⟨hx,u⟩ ⟨hy,v⟩
    refine ⟨S.add_homog _ _ _ hx hy,?_⟩
    rcases u with ⟨rfl,a⟩ | ⟨i,rfl,a⟩ <;> rcases v with ⟨h,b⟩ | ⟨j,h,b⟩
    · exact .inl ⟨rfl,by simp only [a,b,S.zero_add]⟩
    · omega
    · omega
    · obtain rfl : i = j := by omega
      exact .inr ⟨i,rfl,S.add_homog _ _ _ a b⟩
  neg_homog := by
    rintro n x ⟨hx,u⟩
    refine ⟨S.neg_homog _ _ hx,?_⟩
    rcases u with ⟨rfl,a⟩ | ⟨i,rfl,a⟩
    · exact .inl ⟨rfl,by change S.neg x.2 = _; rw [a]; exact neg_zero⟩
    · exact .inr ⟨i,rfl,S.neg_homog _ _ a⟩
  smul_homog := by
    rintro p q r x hr ⟨hx,u⟩
    refine ⟨S.mul_homog _ _ _ _ hr hx,?_⟩
    rcases u with ⟨rfl,a⟩ | ⟨i,rfl,a⟩
    · have z : S.mul r x.2 = S.zero := by rw [a,mz]
      cases p with
      | zero => exact .inl ⟨rfl,z⟩
      | succ k => exact .inr ⟨k,rfl,z.symm ▸ S.zero_homog k⟩
    · exact .inr ⟨p+i,rfl,S.mul_homog _ _ _ _ hr a⟩
  d_homog := by
    rintro n x ⟨hx,u⟩
    unfold twistedS1Homog twistedS1Diff
    dsimp only
    rcases u with ⟨rfl,a⟩ | ⟨i,rfl,a⟩
    · rw [a,S.eps_zero,zm,S.add_zero,dz]
      exact ⟨S.d_homog _ _ hx,.inr ⟨0,rfl,S.zero_homog _⟩⟩
    · have g : S.IsHomog i (S.eps x.2) := by
        by_cases h : i % 2 = 0
        · rwa [S.eps_homog_even _ _ h a]
        rw [S.eps_homog_odd i _ (by omega) a]
        exact S.neg_homog _ _ a
      exact ⟨S.add_homog _ _ _ (S.d_homog _ _ hx) (S.mul_homog i 2 _ _ g he),
        .inr ⟨i+1,rfl,S.d_homog _ _ a⟩⟩

lemma realizes (e : S.carrier) (h : S.IsHomog 2 e) (d : S.d e = S.zero) :
    IsTwistedS1Bundle S e (bundle e h d) :=
  ⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl⟩


lemma gauge (a b : S.carrier) (ha : IsCDGACocycle S 2 a) (hb : IsCDGACocycle S 2 b) :
    (∃ c, S.IsHomog 1 c ∧
      ∀ x, twistedS1Diff S b (gaugeMap S c x) = gaugeMap S c (twistedS1Diff S a x)) ↔
      CDGACohomologous S 2 a b := by
  constructor
  · rintro ⟨c,hc,h⟩
    have g : S.add (S.d c) b = a := by
      simpa only [twistedS1Diff,gaugeMap,S.one_mul,S.zero_add,S.eps_one,d1,dz,zm,
        S.add_zero] using congrArg Prod.fst (h (S.zero,S.one))
    refine ⟨ha,hb,S.add_homog _ _ _ ha.1 (S.neg_homog _ _ hb.1),.inr ⟨1,rfl,c,hc,?_⟩⟩
    rw [← g,S.add_assoc,S.add_comm b,S.neg_add_cancel,S.add_zero]
  · rintro ⟨_,_,_,h⟩
    rcases h with ⟨h,_⟩ | ⟨k,h,c,hc,d⟩
    · omega
    obtain rfl : k = 1 := by omega
    have g : S.add (S.d c) b = a := by
      rw [d,S.add_assoc,S.neg_add_cancel,S.add_zero]
    refine ⟨c,hc,fun x => ?_⟩
    simp only [twistedS1Diff,gaugeMap,S.d_add,S.leibniz,S.add_assoc]
    rw [← S.left_distrib,g,S.add_comm (S.mul (S.d x.2) c)]

def E : CDGA where
  carrier := ℤ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  eps := id
  d := fun _ => 0
  IsHomog n a := n % 2 = 0 ∨ a = 0
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  neg_add_cancel := neg_add_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  right_distrib := add_mul
  eps_zero := rfl
  eps_one := rfl
  eps_add := by intros; rfl
  eps_mul := by intros; rfl
  eps_invol := by intros; rfl
  d_add := by intros; rfl
  d_sq := by intros; rfl
  d_eps := by intros; rfl
  leibniz := by intros; simp
  zero_homog := fun _ => .inr rfl
  one_homog := .inl rfl
  add_homog := by intros; omega
  neg_homog := by intros; omega
  mul_homog := by
    rintro p q a b (hp|rfl) (hq|rfl)
    · left; omega
    all_goals right; simp
  d_homog := fun _ _ _ => .inr rfl
  eps_homog_even := by intros; rfl
  eps_homog_odd := by intros; simp only [id_eq]; omega
  graded_comm := by
    rintro p q a b (hp|rfl) (hq|rfl)
    · simp [Nat.mul_mod,hp,mul_comm]
    all_goals simp

def T (e : ℤ) := bundle (S := E) e (.inl rfl) rfl

lemma kill (m : (T 1).carrier) (h : IsModCocycle (T 1) 2 m) :
    IsModCoboundary (T 1) 2 m := by
  change ℤ × ℤ at m
  have g : 0 + m.2 * 1 = (0 : ℤ) := congrArg Prod.fst h.2
  simp at g
  refine ⟨h.1,.inr ⟨1,rfl,show (T 1).carrier from ((0 : ℤ),m.1),?_,?_⟩⟩
  · exact ⟨.inr rfl,.inr ⟨0,rfl,.inl rfl⟩⟩
  · change ((0 : ℤ) + m.1 * 1,(0 : ℤ)) = m
    rw [mul_one,zero_add,← g]

def w : (T 0).carrier := ((1 : ℤ),(0 : ℤ))

lemma live : IsModCocycle (T 0) 2 w ∧ ¬ IsModCoboundary (T 0) 2 w := by
  refine ⟨⟨⟨.inl rfl,.inr ⟨1,rfl,.inr rfl⟩⟩,rfl⟩,?_⟩
  rintro ⟨_,⟨h,_⟩ | ⟨_,_,y,_,d⟩⟩
  · omega
  · change ℤ × ℤ at y
    have g : 0 + y.2 * 0 = (1 : ℤ) := congrArg Prod.fst d
    simp at g

end OMA.Aux_mo_319308

open OMA.Aux_mo_319308

theorem OMA.solution : type_of% @OMA.S_mo_319308.main := by
  refine ⟨fun _ => functorial,fun _ => action,?_,fun _ => gauge,?_⟩
  · exact fun _ e h => ⟨sq e,fun d => ⟨_,realizes e h d⟩⟩
  · refine ⟨E,E.one,T 0,T 1,⟨.inl rfl,rfl⟩,realizes (S := E) E.zero (.inl rfl) rfl,
      realizes (S := E) E.one (.inl rfl) rfl,kill,⟨w,live⟩,?_⟩
    exact fun f => ⟨w,live.1,live.2,kill _ ((functorial _ _ f 2).1 _ live.1)⟩

