import OMAStatements.S_mo_264582
import Mathlib

-- Problem: mo-264582
-- Upstream: https://mathoverflow.net/questions/264582
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_264582
open OMA.S_mo_264582
variable {K : CommRing2}

scoped instance algRing (A : RealAlg K) : Ring A.Carrier :=
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Mul A.Carrier := ⟨A.mul⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : One A.Carrier := ⟨A.one⟩
  Ring.ofMinimalAxioms A.add_assoc A.zero_add A.neg_add_cancel A.mul_assoc
    A.one_mul A.mul_one A.left_distrib A.right_distrib

lemma sn (A : RealAlg K) (r : K.Carrier) (a : A.Carrier) :
    A.smul r (-a) = -A.smul r a := by
  apply eq_neg_of_add_eq_zero_left
  change A.add _ _ = A.zero
  rw [← A.smul_add, show A.add (-a) a = A.zero from A.neg_add_cancel a, A.smul_zero]

lemma half (A : RealAlg K) (a : A.Carrier) :
    A.smul K.half a + A.smul K.half a = a := by
  change A.add _ _ = _
  rw [← A.add_smul, K.half_add_half, A.one_smul]

lemma fixedNeg (A : RealAlg K) (a : A.Carrier) (h : -a = a) : a = 0 := by
  have t := half A a
  have e := (congrArg (A.smul K.half) h.symm).trans (sn A _ _)
  exact t.symm.trans ((congrArg (· + A.smul K.half a) e).trans (neg_add_cancel _))

def cx (A : RealAlg K) : RealStarAlg K where
  Carrier := A.Carrier × A.Carrier
  zero := (0,0)
  one := (1,0)
  add a b := (a.1+b.1,a.2+b.2)
  neg a := (-a.1,-a.2)
  mul a b := (a.1*b.1 + -(a.2*b.2),a.1*b.2+a.2*b.1)
  smul r a := (A.smul r a.1,A.smul r a.2)
  J a := (-a.2,a.1)
  tau a := (a.1,-a.2)
  add_assoc := by intros; simp [add_assoc]
  add_comm := by intros; simp [add_comm]
  zero_add := by intros; simp
  neg_add_cancel := by intros; simp
  mul_assoc := by intros; apply Prod.ext <;> dsimp <;> noncomm_ring
  one_mul := by intros; simp
  mul_one := by intros; simp
  left_distrib := by intros; apply Prod.ext <;> dsimp <;> noncomm_ring
  right_distrib := by intros; apply Prod.ext <;> dsimp <;> noncomm_ring
  smul_zero := fun r => Prod.ext (A.smul_zero r) (A.smul_zero r)
  smul_add := fun r a b => Prod.ext (A.smul_add r _ _) (A.smul_add r _ _)
  add_smul := fun r s a => Prod.ext (A.add_smul r s _) (A.add_smul r s _)
  mul_smul := fun r s a => Prod.ext (A.mul_smul r s _) (A.mul_smul r s _)
  one_smul := fun a => Prod.ext (A.one_smul _) (A.one_smul _)
  smul_mul_left := by
    have m (r) (x y : A.Carrier) : A.smul r x * y = A.smul r (x*y) := A.smul_mul_left _ _ _
    have d (r) (x y : A.Carrier) : A.smul r (x+y) = A.smul r x + A.smul r y := A.smul_add _ _ _
    intros; simp only [m,d,sn]
  smul_mul_right := by
    have m (r) (x y : A.Carrier) : x * A.smul r y = A.smul r (x*y) := A.smul_mul_right _ _ _
    have d (r) (x y : A.Carrier) : A.smul r (x+y) = A.smul r x + A.smul r y := A.smul_add _ _ _
    intros; simp only [m,d,sn]
  J_add := by intros; simp [add_comm]
  J_smul := by intros; simp [sn]
  J_sq := by intros; rfl
  J_mul_left := by intros; simp [add_comm]
  J_mul_right := by intros; simp [add_comm]
  tau_zero := by simp
  tau_one := by simp
  tau_add := by intros; simp [add_comm]
  tau_neg := by intros; rfl
  tau_mul := by intros; simp [add_comm]
  tau_smul := by intros; simp [sn]
  tau_J := by intros; simp
  tau_invol := by intros; simp

def fixA (B : RealStarAlg K) : RealAlg K where
  Carrier := {x : B.Carrier // B.tau x = x}
  zero := ⟨B.zero,B.tau_zero⟩
  one := ⟨B.one,B.tau_one⟩
  add a b := ⟨B.add a b, by rw [B.tau_add,a.property,b.property]⟩
  neg a := ⟨B.neg a, by rw [B.tau_neg,a.property]⟩
  mul a b := ⟨B.mul a b, by rw [B.tau_mul,a.property,b.property]⟩
  smul r a := ⟨B.smul r a, by rw [B.tau_smul,a.property]⟩
  add_assoc := by intros; exact Subtype.ext (B.add_assoc _ _ _)
  add_comm := by intros; exact Subtype.ext (B.add_comm _ _)
  zero_add := by intros; exact Subtype.ext (B.zero_add _)
  neg_add_cancel := by intros; exact Subtype.ext (B.neg_add_cancel _)
  mul_assoc := by intros; exact Subtype.ext (B.mul_assoc _ _ _)
  one_mul := by intros; exact Subtype.ext (B.one_mul _)
  mul_one := by intros; exact Subtype.ext (B.mul_one _)
  left_distrib := by intros; exact Subtype.ext (B.left_distrib _ _ _)
  right_distrib := by intros; exact Subtype.ext (B.right_distrib _ _ _)
  smul_zero := by intros; exact Subtype.ext (B.smul_zero _)
  smul_add := by intros; exact Subtype.ext (B.smul_add _ _ _)
  add_smul := by intros; exact Subtype.ext (B.add_smul _ _ _)
  mul_smul := by intros; exact Subtype.ext (B.mul_smul _ _ _)
  one_smul := by intros; exact Subtype.ext (B.one_smul _)
  smul_mul_left := by intros; exact Subtype.ext (B.smul_mul_left _ _ _)
  smul_mul_right := by intros; exact Subtype.ext (B.smul_mul_right _ _ _)

def unitIso (A : RealAlg K) : RealAlgIso (fixA (cx A)) A where
  toHom := {
    toFun := fun x => x.val.1
    map_zero := rfl
    map_one := rfl
    map_add := by intros; rfl
    map_neg := by intros; rfl
    map_smul := by intros; rfl
    map_mul := by
      intro x y
      have h := fixedNeg A x.val.2 (congrArg Prod.snd x.property)
      change x.val.1*y.val.1 + -(x.val.2*y.val.2) = x.val.1*y.val.1
      simp [h] }
  invHom := {
    toFun := fun a => ⟨(a,0), Prod.ext rfl (neg_zero)⟩
    map_zero := rfl
    map_one := rfl
    map_add := by intros; exact Subtype.ext (Prod.ext rfl (zero_add (0 : A.Carrier)).symm)
    map_neg := by intros; exact Subtype.ext (Prod.ext rfl neg_zero.symm)
    map_smul := by intro r a; exact Subtype.ext (Prod.ext rfl (A.smul_zero r).symm)
    map_mul := by
      intro a b
      apply Subtype.ext
      change (a*b,(0 : A.Carrier)) = (a*b + -(0*0),a*0+0*b)
      simp }
  left_inv := fun x => Subtype.ext (Prod.ext rfl
    (fixedNeg A x.val.2 (congrArg Prod.snd x.property)).symm)
  right_inv := by intros; rfl

noncomputable def isoOfBij {A B : RealStarAlg K} (f : RealStarAlgHom A B)
    (h : Function.Bijective f.toFun) : RealStarAlgIso A B :=
  let g := Equiv.ofBijective f.toFun h
  have t (b) : f.toFun (g.symm b) = b := g.apply_symm_apply b
  { toHom := f
    invHom := {
      toFun := g.symm
      map_zero := by apply h.1; simp only [t, f.map_zero]
      map_one := by apply h.1; simp only [t, f.map_one]
      map_add := by intros; apply h.1; simp only [t, f.map_add]
      map_neg := by intros; apply h.1; simp only [t, f.map_neg]
      map_mul := by intros; apply h.1; simp only [t, f.map_mul]
      map_smul := by intros; apply h.1; simp only [t, f.map_smul]
      map_J := by intros; apply h.1; simp only [t, f.map_J]
      map_tau := by intros; apply h.1; simp only [t, f.map_tau]
    }
    left_inv := g.symm_apply_apply
    right_inv := t }

variable (B : RealStarAlg K)
lemma ja (a b : B.Carrier) : B.J (a+b) = B.J a + B.J b := B.J_add _ _
lemma js (a : B.Carrier) : B.J (B.J a) = -a := B.J_sq _
lemma jz : B.J 0 = 0 := by
  have h := ja B 0 0
  simpa using h.symm
lemma jn (a : B.Carrier) : B.J (-a) = -B.J a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ja, neg_add_cancel, jz]

def join : RealStarAlgHom (cx (fixA B)) B where
  toFun x := B.add x.1.val (B.J x.2.val)
  map_zero := by change (0 : B.Carrier) + B.J 0 = 0; simp [jz]
  map_one := by change (1 : B.Carrier) + B.J 0 = 1; simp [jz]
  map_add := by
    rintro ⟨⟨a,_⟩,⟨b,_⟩⟩ ⟨⟨c,_⟩,⟨d,_⟩⟩
    change a+c+B.J (b+d) = a+B.J b+(c+B.J d)
    rw [ja]; abel
  map_neg := by
    rintro ⟨⟨a,_⟩,⟨b,_⟩⟩
    change -a+B.J (-b) = -(a+B.J b)
    rw [jn]; abel
  map_mul := by
    rintro ⟨⟨a,_⟩,⟨b,_⟩⟩ ⟨⟨c,_⟩,⟨d,_⟩⟩
    have l (x y : B.Carrier) : B.J x * y = B.J (x*y) := B.J_mul_left _ _
    have r (x y : B.Carrier) : x * B.J y = B.J (x*y) := B.J_mul_right _ _
    change a*c + -(b*d) + B.J (a*d+b*c) = (a+B.J b)*(c+B.J d)
    simp only [add_mul,mul_add,l,r,js,ja]
    abel
  map_smul := by
    rintro r ⟨⟨a,_⟩,⟨b,_⟩⟩
    change B.add (B.smul r a) (B.J (B.smul r b)) = B.smul r (B.add a (B.J b))
    rw [B.smul_add,B.J_smul]
  map_J := by
    rintro ⟨⟨a,_⟩,⟨b,_⟩⟩
    change -b+B.J a = B.J (a+B.J b)
    rw [ja,js,add_comm]
  map_tau := by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    change B.add a (B.J (-b)) = B.tau (B.add a (B.J b))
    rw [B.tau_add,B.tau_J,ha,hb,jn]
    rfl

lemma ta (a b : B.Carrier) : B.tau (a+b) = B.tau a + B.tau b := B.tau_add _ _
lemma tj (a : B.Carrier) : B.tau (B.J a) = -B.J (B.tau a) := B.tau_J _
lemma dh (a : B.Carrier) : B.smul K.half (a+a) = a :=
  (B.smul_add _ _ _).trans (half B.toRealAlg a)

lemma bij : Function.Bijective (join B).toFun := by
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨c,hc⟩,⟨d,hd⟩⟩ h
    change a+B.J b = c+B.J d at h
    have t := congrArg B.tau h
    rw [ta,ta,tj,tj,ha,hb,hc,hd] at t
    have e : a+a = c+c := by
      calc
        _ = (a+B.J b)+(a+ -B.J b) := by abel
        _ = _ := by rw [h,t]; abel
    have ac : a = c := by simpa only [dh] using congrArg (B.smul K.half) e
    rw [ac] at h
    have bd := congrArg B.J (add_left_cancel h)
    rw [js,js] at bd
    exact Prod.ext (Subtype.ext ac) (Subtype.ext (neg_inj.mp bd))
  · intro x
    let re (z : B.Carrier) : (fixA B).Carrier :=
      ⟨B.smul K.half (z+B.tau z), by rw [B.tau_smul,ta,B.tau_invol,add_comm]⟩
    refine ⟨(re x,re (-B.J x)), ?_⟩
    change B.smul K.half (x+B.tau x) +
      B.J (B.smul K.half (-B.J x + B.tau (-B.J x))) = x
    have tn (z : B.Carrier) : B.tau (-z) = -B.tau z := B.tau_neg _
    have s (a b : B.Carrier) : B.smul K.half a + B.smul K.half b =
        B.smul K.half (a+b) := (B.smul_add _ _ _).symm
    rw [B.J_smul,tn,tj,neg_neg,ja,jn,js,js,neg_neg,s,
      show x+B.tau x+(x+ -B.tau x) = x+x by abel,dh]

lemma reduce8 (p : Nat) : PeriodEquiv (p,0) (p%8,0) := by
  by_cases h : p < 8
  · rw [Nat.mod_eq_of_lt h]; exact .refl _
  have e := PeriodEquiv.step80 (p-8) 0
  rw [show p-8+8=p by omega] at e
  exact e.trans (by simpa only [show (p-8)%8=p%8 by omega] using reduce8 (p-8))
termination_by p

lemma reduce (p q : Nat) : PeriodEquiv (p,q) ((p+7*q)%8,0) := by
  induction q generalizing p with
  | zero => simpa using reduce8 p
  | succ q ih =>
    refine (PeriodEquiv.step80 p (q+1)).symm.trans ((PeriodEquiv.step11 (p+7) q).trans ?_)
    rw [show p+7*(q+1)=p+7+7*q by omega]
    exact ih _

def idx (x : Nat × Nat) := (x.1+7*x.2)%8
lemma invIdx {x y} (h : PeriodEquiv x y) : idx x = idx y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | step11 | step80 => simp only [idx]; omega

scoped instance kr (L : CommRing2) : CommRing L.Carrier :=
  { algRing (ScalarAlg L) with mul_comm := L.mul_comm }

def mat (L : CommRing2) : RealAlg L where
  Carrier := Matrix (Fin 2) (Fin 2) L.Carrier
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  smul := (· • ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  right_distrib := add_mul
  smul_zero := smul_zero
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := by intro r s a; ext i j; exact L.mul_assoc r s (a i j)
  one_smul := fun a => one_smul L.Carrier a
  smul_mul_left := smul_mul_assoc
  smul_mul_right := mul_smul_comm

def gen (L : CommRing2) : CliffordGen L 1 1 (mat L) where
  pos _ := (!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) L.Carrier)
  negGen _ := (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) L.Carrier)
  pos_anti := by intro i j h; exact (h (Subsingleton.elim i j)).elim
  neg_anti := by intro i j h; exact (h (Subsingleton.elim i j)).elim
  pos_sq := by
    intros
    dsimp only [mat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  neg_sq := by
    intros
    dsimp only [mat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  mixed_anti := by
    intros
    dsimp only [mat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

def rat : CommRing2 where
  Carrier := ℚ
  zero := 0
  one := 1
  half := 1/2
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  half_add_half := by norm_num

def back {G H I : AbGrp} (f : AbIso G H) (g : AbIso I G) : AbIso H I where
  toFun x := g.invFun (f.invFun x)
  invFun x := f.toFun (g.toFun x)
  map_add := by intros; rw [f.inv_add,g.inv_add]
  inv_add := by intros; rw [g.map_add,f.map_add]
  left_inv := by intros; rw [g.right_inv,f.right_inv]
  right_inv := by intros; rw [f.left_inv,g.left_inv]

end OMA.Aux_mo_264582

open OMA.S_mo_264582 OMA.Aux_mo_264582

theorem OMA.solution : type_of% @OMA.S_mo_264582.main := by
  refine ⟨?_,⟨?_,?_⟩,⟨?_,rat,?_⟩⟩
  · intro K
    have iso (B : RealStarAlg K) := isoOfBij (join B) (bij B)
    refine ⟨cx,fixA,fun A => ⟨unitIso A⟩,fun B => ⟨iso B⟩,?_,⟨mat K,⟨gen K⟩⟩,?_⟩
    · intro p q A C
      have hp (j) : C.pos j * C.pos j = 1 := C.pos_sq j
      have hn (k) : C.negGen k * C.negGen k = -1 := C.neg_sq k
      have hm (j k) : C.pos j * C.negGen k + C.negGen k * C.pos j = 0 := C.mixed_anti j k
      refine ⟨fun j => (C.pos j,0),fun k => (0,C.negGen k),?_,?_,?_,?_,?_⟩
      all_goals
        intros
        dsimp only [cx]
        simp [hp,hn,hm]
    · intro KK B
      exact ⟨back (KK.KKR_iso_left (iso B)) (KK.compat (fixA B) (ScalarAlg K))⟩
  · exact fun p q => ⟨_,Nat.mod_lt _ (by decide),rfl,reduce p q⟩
  · intro a b c d
    refine ⟨fun h => invIdx h,fun h => (reduce a b).trans ?_⟩
    rw [h]
    exact (reduce c d).symm
  · intro K hk
    constructor
    · intro p f hf x y
      have t := congrArg Prod.snd (congrFun (congrFun hf x) y)
      change K.neg (f x (fun i => K.neg (y i))).2 = (f x y).2 at t
      rw [Subsingleton.elim (fun i => K.neg (y i)) y] at t
      have z := fixedNeg (ScalarAlg K) (f x y).2 t
      refine ⟨z,fun h => hk (f x y).1 ?_⟩
      have u := congrArg Prod.fst h
      change (f x y).1 * (f x y).1 + -((f x y).2 * (f x y).2) = - (1 : K.Carrier) at u
      change (f x y).2 = (0 : K.Carrier) at z
      change (f x y).1 * (f x y).1 = -(1 : K.Carrier)
      simpa [z] using u
    · intro p q hq
      let i : Fin q := ⟨0,hq⟩
      refine ⟨fun _ y => (K.zero,y i),fun _ => K.zero,fun _ => K.one,?_,?_⟩
      · funext x y
        exact Prod.ext rfl (neg_neg (y i))
      · change ((0:K.Carrier)*0 + -(1*1), (0:K.Carrier)*1+1*0) = (-1,0)
        simp
  · change ∀ x : ℚ, x*x ≠ -1
    intro x
    nlinarith [sq_nonneg (x : ℚ)]
