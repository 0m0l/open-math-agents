import OMAStatements.S_mo_237875
import Mathlib

-- Problem: mo-237875
-- Upstream: https://mathoverflow.net/questions/237875
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_237875
open OMA.S_mo_237875
variable {R : CommRingData} {X Y A B W : ModuleData R}

lemma mz (f : LinMap X Y) : f.toFun X.zero = Y.zero := by
  have h := congrArg (Y.add (Y.neg (f.toFun X.zero))) (f.map_add X.zero X.zero)
  rw [X.zero_add, ← Y.add_assoc, Y.add_left_neg, Y.zero_add] at h
  exact h.symm

lemma az (x : X.carrier) : X.add x X.zero = x := by rw [X.add_comm, X.zero_add]

lemma subeq (x y : X.carrier) : X.add x (X.neg y) = X.zero ↔ x = y := by
  constructor
  · intro h
    have e := congrArg (fun t => X.add t y) h
    simp only [X.add_assoc, X.add_left_neg, az, X.zero_add] at e
    exact e
  · rintro rfl
    rw [X.add_comm, X.add_left_neg]

lemma nz (M : ModuleData R) : M.neg M.zero = M.zero := by
  simpa only [az] using M.add_left_neg M.zero

lemma extL {f g : LinMap X Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  simp only [LinMap.mk.injEq]; exact funext h

def primal (a : LinMap A Y) (b : LinMap Y B) (f : LinMap X Y) :=
  (∀ x u, a.toFun u = f.toFun x → x = X.zero) ∧
  (∀ y, b.toFun y = B.zero → ∃ x u, a.toFun u = Y.add (f.toFun x) (Y.neg y))

def dual (a : LinMap A Y) (b : LinMap Y B) (f : LinMap X Y) (M : ModuleData R) :=
  (∀ p : LinMap Y M, (∀ u, p.toFun (a.toFun u) = M.zero) →
    (∀ x, p.toFun (f.toFun x) = M.zero) →
    ∃ q : LinMap B M, ∀ y, q.toFun (b.toFun y) = p.toFun y) ∧
  (∀ t : LinMap X M, ∃ p : LinMap Y M, (∀ u, p.toFun (a.toFun u) = M.zero) ∧
    ∀ x, p.toFun (f.toFun x) = t.toFun x)

variable (C : CochainComplex R) (F : CochainMap (concentratedZero R (regModule R)) C)
abbrev S (R : CommRingData) := concentratedZero R (regModule R)

lemma primalIff : IsQuasiIso F ↔ ∀ i, primal (C.d i) (C.d (i+1)) (F.f (i+1)) := by
  constructor
  · intro h i
    constructor
    · intro x u hu
      obtain ⟨_, e⟩ := h.1 i x rfl ⟨u, hu⟩
      exact e.symm
    · intro y hy
      obtain ⟨x, _, u, hu⟩ := h.2 i y hy
      exact ⟨x,u,hu⟩
  · intro h
    constructor
    · rintro i x _ ⟨u, hu⟩
      exact ⟨(S R |>.obj i).zero, ((h i).1 x u hu).symm⟩
    · intro i y hy
      obtain ⟨x,u,hu⟩ := (h i).2 y hy
      exact ⟨x,rfl,u,hu⟩

def atDegree {D E : CochainComplex R} (G : CochainMap D E) (i : Int) :=
  (∀ x, IsCocycle D (i+1) x → IsCoboundaryAtSucc E i ((G.f (i+1)).toFun x) →
    IsCoboundaryAtSucc D i x) ∧
  (∀ y, IsCocycle E (i+1) y → ∃ x, IsCocycle D (i+1) x ∧
    IsCoboundaryAtSucc E i ((E.obj (i+1)).add ((G.f (i+1)).toFun x) ((E.obj (i+1)).neg y)))

lemma localAux (M : ModuleData R) (i j l : Int) (e : i+1=j) (e' : j+1=l) :
    ((∀ x : LinMap (C.obj j) M,
      (dualDiffAux C M e).toFun x = (homModule R (C.obj i) M).zero →
      (∃ y, (dualDiffAux (S R) M e').toFun y = compLinMap x (F.f j)) →
      ∃ y, (dualDiffAux C M e').toFun y = x) ∧
    ∀ y : LinMap ((S R).obj j) M,
      (dualDiffAux (S R) M e).toFun y = (homModule R ((S R).obj i) M).zero →
      ∃ x, (dualDiffAux C M e).toFun x = (homModule R (C.obj i) M).zero ∧
        ∃ z, (dualDiffAux (S R) M e').toFun z =
          (homModule R ((S R).obj j) M).add (compLinMap x (F.f j))
            ((homModule R ((S R).obj j) M).neg y)) ↔
    dual (C.d i) (C.d (i+1)) (F.f (i+1)) M := by
  subst j l
  dsimp only [dualDiffAux]
  constructor
  · intro h
    constructor
    · intro p hp hf
      obtain ⟨q,hq⟩ := h.1 p (extL hp) ⟨zeroLinMap _ _, extL (fun x => (hf x).symm)⟩
      exact ⟨q, fun y => congrArg (fun g : LinMap _ M => g.toFun y) hq⟩
    · intro t
      obtain ⟨p,hp,q,hq⟩ := h.2 t (extL fun _ => mz t)
      refine ⟨p, fun u => congrArg (fun g : LinMap _ M => g.toFun u) hp, fun x => (subeq _ _).mp ?_⟩
      exact (congrArg (fun g : LinMap _ M => g.toFun x) hq).symm.trans (mz q)
  · intro h
    constructor
    · rintro p hp ⟨q,hq⟩
      obtain ⟨t,ht⟩ := h.1 p (fun u => congrArg (fun g : LinMap _ M => g.toFun u) hp)
        (fun x => (congrArg (fun g : LinMap _ M => g.toFun x) hq).symm.trans (mz q))
      exact ⟨t,extL ht⟩
    · intro t _
      obtain ⟨p,hp,hf⟩ := h.2 t
      exact ⟨p,extL hp,zeroLinMap _ _,extL fun x => ((subeq _ _).mpr (hf x)).symm⟩

lemma localDual (M : ModuleData R) (d n i : Int) (hi : d - (n+1+1) = i) :
    atDegree (grothendieckTraceMap R C M d F) n ↔
    dual (C.d i) (C.d (i+1)) (F.f (i+1)) M := by
  unfold atDegree IsCocycle IsCoboundaryAtSucc
  dsimp only [grothendieckTraceMap, dualComplex]
  subst i
  exact localAux C F M _ (d-(n+1)) (d-n) (by omega) (by omega)

lemma traceIff (M : ModuleData R) (d : Int) :
    IsQuasiIso (grothendieckTraceMap R C M d F) ↔
    ∀ i, dual (C.d i) (C.d (i+1)) (F.f (i+1)) M := by
  constructor
  · intro h i
    exact (localDual C F M d (d-i-2) i (by omega)).mp ⟨h.1 _,h.2 _⟩
  · intro h
    have H := fun n => (localDual C F M d n _ rfl).mpr (h _)
    exact ⟨fun n => (H n).1,fun n => (H n).2⟩

lemma mn (f : LinMap X Y) (x : X.carrier) :
    f.toFun (X.neg x) = Y.neg (f.toFun x) := by
  have h := congrArg (Y.add (Y.neg (f.toFun x))) (f.map_add x (X.neg x))
  rw [← Y.add_assoc, Y.add_left_neg, Y.zero_add, (subeq x x).mpr rfl, mz, az] at h
  exact h.symm

def kerM (g : LinMap X Y) : ModuleData R where
  carrier := {x // g.toFun x = Y.zero}
  zero := ⟨_,mz g⟩
  add x y := ⟨X.add x.val y.val, by rw [g.map_add,x.property,y.property,Y.zero_add]⟩
  neg x := ⟨X.neg x.val, by rw [mn,x.property,nz]⟩
  smul r x := ⟨X.smul r x.val, by
    rw [g.map_smul,x.property]
    exact ((zeroLinMap X Y).map_smul r X.zero).symm⟩
  add_assoc _ _ _ := Subtype.ext (X.add_assoc _ _ _)
  zero_add _ := Subtype.ext (X.zero_add _)
  add_comm _ _ := Subtype.ext (X.add_comm _ _)
  add_left_neg _ := Subtype.ext (X.add_left_neg _)
  one_smul _ := Subtype.ext (X.one_smul _)
  mul_smul _ _ _ := Subtype.ext (X.mul_smul _ _ _)
  smul_add _ _ _ := Subtype.ext (X.smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (X.add_smul _ _ _)

lemma factor (inj : IsInjectiveDualizing R W) (g : LinMap X Y) (t : LinMap X W)
    (h : ∀ x, g.toFun x = Y.zero → t.toFun x = W.zero) :
    ∃ p : LinMap Y W, ∀ x, p.toFun (g.toFun x) = t.toFun x :=
  inj (kerM g) X Y ⟨fun x => x.val,fun _ _ => rfl,fun _ _ => rfl⟩ g
    (fun x => x.property) (fun x hx => ⟨⟨x,hx⟩,rfl⟩) t (fun x => h _ x.property)

lemma flipSub {x y z : Y.carrier} (h : z = Y.add x (Y.neg y)) :
    Y.add x (Y.neg z) = y := by
  apply (subeq _ _).mp
  rw [Y.add_assoc,Y.add_comm (Y.neg z),← Y.add_assoc,← h,(subeq z z).mpr rfl]

variable (a : LinMap A Y) (b : LinMap Y B) (f : LinMap X Y)

def joinL : LinMap (prodModule X A) Y where
  toFun p := Y.add (f.toFun p.1) (Y.neg (a.toFun p.2))
  map_add p q := by
    let g : LinMap A Y := (homModule R A Y).neg a
    change Y.add (f.toFun (X.add p.1 q.1)) (g.toFun (A.add p.2 q.2)) =
      Y.add (Y.add (f.toFun p.1) (g.toFun p.2)) (Y.add (f.toFun q.1) (g.toFun q.2))
    rw [f.map_add,g.map_add,Y.add_assoc,← Y.add_assoc (f.toFun q.1),
      Y.add_comm (f.toFun q.1),Y.add_assoc, Y.add_assoc]
  map_smul r p := by
    let g : LinMap A Y := (homModule R A Y).neg a
    exact (congrArg₂ Y.add (f.map_smul r p.1) (g.map_smul r p.2)).trans
      (Y.smul_add r _ _).symm

lemma dualOf (inj : IsInjectiveDualizing R W) (h : primal a b f) : dual a b f W := by
  constructor
  · intro p ha hf
    apply factor inj
    intro y hy
    obtain ⟨x,u,hu⟩ := h.2 y hy
    rw [← flipSub hu,p.map_add,mn,ha,hf,nz,W.zero_add]
  · intro t
    let s : LinMap (prodModule X A) W :=
      ⟨fun p => t.toFun p.1,fun p q => t.map_add p.1 q.1,fun r p => t.map_smul r p.1⟩
    obtain ⟨p,hp⟩ := factor inj (joinL a f) s (by
      intro v hv
      change t.toFun v.1 = _
      rw [h.1 v.1 v.2 ((subeq _ _).mp hv).symm,mz])
    refine ⟨p,?_,?_⟩
    · intro u
      have e := hp (X.zero,u)
      change p.toFun (Y.add (f.toFun X.zero) (Y.neg (a.toFun u))) = t.toFun X.zero at e
      rw [mz,Y.zero_add,mn,mz] at e
      have k := W.add_left_neg (p.toFun (a.toFun u))
      rwa [e,W.zero_add] at k
    · intro x
      have e := hp (x,A.zero)
      change p.toFun (Y.add (f.toFun x) (Y.neg (a.toFun A.zero))) = t.toFun x at e
      rwa [mz,nz,az] at e

lemma primalOf (faith : IsFaithfulDualizing R W) (h : dual a b f W) : primal a b f := by
  constructor
  · intro x u hu
    by_contra hx
    obtain ⟨t,_,ht⟩ := faith X X (zeroLinMap X X) x (fun ⟨_,e⟩ => hx e.symm)
    obtain ⟨p,ha,hf⟩ := h.2 t
    exact ht (by rw [← hf,← hu,ha])
  · intro y hy
    by_contra hno
    obtain ⟨p,hp,hn⟩ := faith _ _ (joinL a f) y (by
      rintro ⟨⟨x,u⟩,e⟩
      exact hno ⟨x,u,(flipSub (x := f.toFun x) (y := a.toFun u) e.symm).symm⟩)
    have aux (x : X.carrier) (u : A.carrier) : p.toFun (f.toFun x) = p.toFun (a.toFun u) := by
      have e := hp (x,u)
      change p.toFun (Y.add (f.toFun x) (Y.neg (a.toFun u))) = _ at e
      rwa [p.map_add,mn,subeq] at e
    obtain ⟨q,hq⟩ := h.1 p (fun u => by rw [← aux X.zero,mz,mz])
      (fun x => by rw [aux x A.zero,mz,mz])
    exact hn (by rw [← hq,hy,mz])

lemma homotopy (M : ModuleData R) (d : Int) (H : ChainHomotopyEquiv (S R) C F) :
    IsQuasiIso (grothendieckTraceMap R C M d F) := by
  apply (traceIff C F M d).mpr
  intro i
  constructor
  · intro p ha hf
    let q : LinMap (C.obj (i+1+1)) M :=
      (homModule R _ M).neg (compLinMap p (H.hD (i+1)))
    refine ⟨q,fun y => ?_⟩
    have e := congrArg p.toFun (H.right_inv i y)
    rw [p.map_add,p.map_add,hf,ha,M.zero_add,M.zero_add,mn] at e
    change M.neg (p.toFun ((H.hD (i+1)).toFun ((C.d (i+1)).toFun y))) = _
    rw [← e]
    exact (subeq _ _).mp (M.add_left_neg _)
  · intro t
    refine ⟨compLinMap t (H.inv.f (i+1)),?_,?_⟩
    · intro u
      dsimp only [compLinMap]
      rw [← H.inv.comm]
      exact mz t
    · intro x
      have e := H.left_inv i x
      change _ = ((S R).obj (i+1)).add ((S R).obj (i+1)).zero
        ((H.hC (i+1)).toFun ((S R).obj (i+1+1)).zero) at e
      rw [mz,ModuleData.zero_add,subeq] at e
      exact congrArg t.toFun e

lemma trivialTrace (C' : CochainComplex (zmodRing 1 (Nat.le_refl 1)))
    (M : ModuleData (zmodRing 1 (Nat.le_refl 1))) (d : Int)
    (G : CochainMap (S (zmodRing 1 (Nat.le_refl 1))) C') :
    IsQuasiIso (grothendieckTraceMap _ C' M d G) := by
  have z (x : M.carrier) : x = M.zero := by
    have h := M.add_smul (zmodRing 1 (Nat.le_refl 1)).one (zmodRing 1 (Nat.le_refl 1)).one x
    change M.smul (zmodRing 1 (Nat.le_refl 1)).one x = _ at h
    rw [M.one_smul] at h
    have k := congrArg (M.add (M.neg x)) h
    rw [← M.add_assoc,M.add_left_neg,M.zero_add] at k
    exact k.symm
  apply (traceIff C' G M d).mpr
  intro i
  exact ⟨fun p _ _ => ⟨zeroLinMap _ _, fun y => (z (p.toFun y)).symm⟩,
    fun t => ⟨zeroLinMap _ _,fun _ => rfl,fun x => (z (t.toFun x)).symm⟩⟩

lemma cyclic (m d : Nat) (hm : m ≥ 1) (hd : d ≥ 1) (hdvd : d ∣ m)
    (φ : LinMap (zmodCyclicModule m d hm hd hdvd) (regModule (zmodRing m hm))) :
    ∃ c : (zmodRing m hm).carrier, ∀ x : (zmodCyclicModule m d hm hd hdvd).carrier,
      φ.toFun x = ⟨(c.val * ((m / d) * x.val)) % m, Nat.mod_lt _ hm⟩ := by
  let e : Fin d := ⟨1 % d,Nat.mod_lt _ hd⟩
  let v : Fin m := φ.toFun e
  have act (n : Nat) :
      (φ.toFun ⟨n % d,Nat.mod_lt _ hd⟩).val = (n * v.val) % m := by
    have H := φ.map_smul ⟨n % m,Nat.mod_lt _ hm⟩ e
    change φ.toFun ⟨(n % m * (1 % d)) % d,_⟩ = (⟨(n % m * v.val) % m,_⟩ : Fin m) at H
    have E : (n % m * (1 % d)) % d = n % d := by
      rw [Nat.mul_mod_mod,Nat.mul_one,Nat.mod_mod_of_dvd _ hdvd]
    have K := congrArg Fin.val H
    simp only [Nat.mod_mul_mod] at K
    exact (congrArg (fun x : Fin d => (φ.toFun x).val) (Fin.ext E.symm)).trans K
  have hv : m ∣ d * v.val := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← act]
    have he : (⟨d % d,Nat.mod_lt _ hd⟩ : Fin d) = (zmodCyclicModule m d hm hd hdvd).zero :=
      Fin.ext (Nat.mod_self d)
    rw [he,mz]
    rfl
  have dv : m / d ∣ v.val := by
    apply Nat.dvd_of_mul_dvd_mul_left hd
    rwa [Nat.mul_div_cancel' hdvd]
  obtain ⟨c,hc⟩ := dv
  refine ⟨⟨c % m,Nat.mod_lt _ hm⟩,fun x => Fin.ext ?_⟩
  have hx := act x.val
  have he : (⟨x.val % d,Nat.mod_lt _ hd⟩ : Fin d) = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  rw [he,hc] at hx
  dsimp only
  rw [hx,Nat.mod_mul_mod]
  congr 1
  ac_rfl

lemma detect (m d : Nat) (hm : m ≥ 1) (hd : d ≥ 1) (hdvd : d ∣ m)
    (x : (zmodCyclicModule m d hm hd hdvd).carrier)
    (hx : x ≠ (zmodCyclicModule m d hm hd hdvd).zero) :
    ∃ ψ : LinMap (zmodCyclicModule m d hm hd hdvd) (regModule (zmodRing m hm)),
      ψ.toFun x ≠ (zmodRing m hm).zero := by
  let k := m / d
  have ek : k * d = m := Nat.div_mul_cancel hdvd
  have hk : 0 < k := Nat.pos_of_dvd_of_pos (dvd_refl k) (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.zero_mul] at ek
    omega)
  have lt (y : Fin d) : k * y.val < m := (Nat.mul_lt_mul_of_pos_left y.isLt hk).trans_eq ek
  have red (n : Nat) : k * (n % d) = (k*n) % m := by
    conv => rhs; arg 2; rw [← ek]
    exact (Nat.mul_mod_mul_left k n d).symm
  refine ⟨⟨fun y => ⟨k*y.val,lt y⟩,?_,?_⟩,?_⟩
  · intro y z
    apply Fin.ext
    change k * ((y.val + z.val) % d) = (k*y.val+k*z.val) % m
    rw [red,Nat.mul_add]
  · intro r y
    apply Fin.ext
    change k * ((r.val * y.val) % d) = (r.val*(k*y.val)) % m
    rw [red,Nat.mul_left_comm]
  · intro h
    have e : k*x.val = 0 := congrArg Fin.val h
    exact hx (Fin.ext ((Nat.mul_eq_zero.mp e).resolve_left hk.ne'))

lemma rn (T : CommRingData) : T.neg T.zero = T.zero := nz (regModule T)
lemma ra (x : R.carrier) : R.add x R.zero = x := az (X := regModule R) x

lemma obs (T : CommRingData) (d : Int) (ht : T.one ≠ T.zero) :
    ¬ IsQuasiIso (grothendieckTraceMap T (gorensteinObstructionComplex T)
      (regModule T) d (gorensteinObstructionPullback T)) := by
  intro h
  have H := (traceIff _ _ _ _).mp h 1
  let p : LinMap (p2C2 T) (regModule T) :=
    ⟨fun x => x.val (-1) (-1),fun _ _ => rfl,fun _ _ => rfl⟩
  have ha (u : (p2C1 T).carrier) : p.toFun ((p2Diff1 T).toFun u) = T.zero := by
    change T.add (u.1.val (-1) (-1))
      (T.add (T.neg (u.2.1.val (-1) (-1))) (u.2.2.val (-1) (-1))) = _
    rw [u.1.property (-1) (-1) (by decide),u.2.1.property (-1) (-1) (by decide),
      u.2.2.property (-1) (-1) (by decide),rn,T.zero_add,T.zero_add]
  obtain ⟨q,hq⟩ := H.1 p ha (fun _ => rfl)
  let y : (p2C2 T).carrier := ⟨fun _ _ => T.one,fun _ _ e => (e trivial).elim⟩
  exact ht ((hq y).symm.trans (mz q))

def cut (T : CommRingData) (P Q : Nat → Int → Prop) (D : Int → Prop)
    [DecidablePred D] (h : ∀ a b, P a b → D b → Q a b) :
    LinMap (chartModule T P) (chartModule T Q) where
  toFun x := ⟨fun a b => if D b then x.val a b else T.zero, by
    intro a b hb
    dsimp only
    split
    · rename_i e
      exact x.property a b (fun k => hb (h a b k e))
    · rfl⟩
  map_add x y := by
    apply Subtype.ext
    funext a b
    dsimp only [chartModule]
    split
    · rfl
    · exact (T.zero_add _).symm
  map_smul r x := by
    apply Subtype.ext
    funext a b
    dsimp only [chartModule]
    split
    · rfl
    · exact (zeroLinMap (regModule T) (regModule T)).map_smul r T.zero

abbrev U (T : CommRingData) := prodModule (blowupU0 T) (blowupU1 T)

def retractL (T : CommRingData) : LinMap (U T) (affinePlaneModule T) :=
  compLinMap (cut T (fun a b => b ≤ (a : Int)) (fun a b => 0 ≤ b ∧ b ≤ (a : Int))
    (fun b => 0 ≤ b) (fun _ _ h e => ⟨e,h⟩))
    ⟨fun x => x.2,fun _ _ => rfl,fun _ _ => rfl⟩

def splitL (T : CommRingData) : LinMap (blowupU01 T) (U T) :=
  let l : LinMap (blowupU01 T) (blowupU0 T) :=
    (homModule T _ (blowupU0 T)).neg
      (cut T (fun _ _ => True) (fun _ b => 0 ≤ b) (fun b => 0 ≤ b) (fun _ _ _ e => e))
  let r := cut T (fun _ _ => True) (fun a b => b ≤ (a : Int)) (fun b => b < 0)
    (fun _ _ _ e => by omega)
  ⟨fun x => (l.toFun x,r.toFun x),fun x y => Prod.ext (l.map_add x y) (r.map_add x y),
    fun s x => Prod.ext (l.map_smul s x) (r.map_smul s x)⟩

abbrev V (T : CommRingData) := concentratedZero T (affinePlaneModule T)

def back (T : CommRingData) : CochainMap (blowupA2Cech T) (V T) where
  f n := match n with
    | Int.ofNat 0 => retractL T
    | _ => zeroLinMap _ _
  comm n _ := by
    match n with
    | Int.ofNat 0 => rfl
    | Int.ofNat (_+1) => rfl
    | Int.negSucc 0 => exact (mz (retractL T)).symm
    | Int.negSucc (_+1) => rfl

def htpy (T : CommRingData) (n : Int) :
    LinMap ((blowupA2Cech T).obj (n+1)) ((blowupA2Cech T).obj n) :=
  match n with
  | Int.ofNat 0 => splitL T
  | _ => zeroLinMap _ _

lemma swapNeg (x y : R.carrier) : R.add y (R.neg x) = R.neg (R.add x (R.neg y)) := by
  have e : R.add (R.add x (R.neg y)) (R.add y (R.neg x)) = R.zero := by
    rw [R.add_assoc,← R.add_assoc (R.neg y),R.add_left_neg,R.zero_add,
      R.add_comm,R.add_left_neg]
  have k := congrArg (R.add (R.neg (R.add x (R.neg y)))) e
  rw [← R.add_assoc,R.add_left_neg,R.zero_add,ra] at k
  exact k

lemma leftZero (T : CommRingData) (x : (affinePlaneModule T).carrier) :
    (retractL T).toFun (((blowupA2Pullback T).f 0).toFun x) = x := by
  apply Subtype.ext
  funext a b
  change (if 0 ≤ b then x.val a b else T.zero) = x.val a b
  split
  · rfl
  · rename_i h
    exact (x.property a b (fun e => h e.1)).symm

lemma rightZero (T : CommRingData) (x : (U T).carrier) :
    (U T).add (((blowupA2Pullback T).f 0).toFun ((retractL T).toFun x)) ((U T).neg x) =
    (splitL T).toFun ((blowupDiff0 T).toFun x) := by
  apply Prod.ext
  · apply Subtype.ext
    funext a b
    change T.add (if 0 ≤ b then x.2.val a b else T.zero) (T.neg (x.1.val a b)) =
      T.neg (if 0 ≤ b then T.add (x.1.val a b) (T.neg (x.2.val a b)) else T.zero)
    split
    · exact swapNeg _ _
    · rename_i h
      rw [x.1.property a b h,T.zero_add]
  · apply Subtype.ext
    funext a b
    change T.add (if 0 ≤ b then x.2.val a b else T.zero) (T.neg (x.2.val a b)) =
      if b < 0 then T.add (x.1.val a b) (T.neg (x.2.val a b)) else T.zero
    by_cases h : 0 ≤ b
    · rw [if_pos h,if_neg (not_lt.mpr h),T.add_comm,T.add_left_neg]
    · rw [if_neg h,if_pos (lt_of_not_ge h),x.1.property a b h]

lemma rightOne (T : CommRingData) (x : (blowupU01 T).carrier) :
    (blowupDiff0 T).toFun ((splitL T).toFun x) = (blowupU01 T).neg x := by
  apply Subtype.ext
  funext a b
  change T.add (T.neg (if 0 ≤ b then x.val a b else T.zero))
    (T.neg (if b < 0 then x.val a b else T.zero)) = T.neg (x.val a b)
  by_cases h : 0 ≤ b
  · rw [if_pos h,if_neg (not_lt.mpr h),rn,ra]
  · rw [if_neg h,if_pos (lt_of_not_ge h),rn,T.zero_add]

lemma blow (T : CommRingData) :
    Nonempty (ChainHomotopyEquiv (V T) (blowupA2Cech T) (blowupA2Pullback T)) := by
  refine ⟨back T, fun _ => zeroLinMap _ _, htpy T, ?_, ?_⟩
  · intro n x
    match n with
    | Int.negSucc 0 =>
      change (affinePlaneModule T).add
        ((retractL T).toFun (((blowupA2Pullback T).f 0).toFun x))
        ((affinePlaneModule T).neg x) =
        (affinePlaneModule T).add (affinePlaneModule T).zero (affinePlaneModule T).zero
      exact ((subeq (X := affinePlaneModule T) _ _).mpr (leftZero T x)).trans
        ((affinePlaneModule T).zero_add _).symm
    | Int.negSucc (_+1) => rfl
    | Int.ofNat _ => rfl
  · intro n x
    match n with
    | Int.negSucc 0 =>
      exact (rightZero T x).trans ((U T).zero_add _).symm
    | Int.ofNat 0 =>
      exact ((blowupU01 T).zero_add _).trans
        ((rightOne T x).symm.trans (az _).symm)
    | Int.ofNat (_+1) => rfl
    | Int.negSucc (_+1) => rfl

end OMA.Aux_mo_237875

open OMA.Aux_mo_237875 OMA.S_mo_237875

theorem OMA.solution : type_of% @OMA.S_mo_237875.main := by
  refine ⟨?_,?_,trivialTrace,cyclic,detect,blow,obs,Int.one_ne_zero,?_⟩
  · rintro R C M d F ⟨H⟩
    exact homotopy C F M d H
  · intro R C M d F inj faith
    rw [traceIff,primalIff]
    exact ⟨fun h i => primalOf _ _ _ faith (h i), fun h i => dualOf _ _ _ inj (h i)⟩
  · intro m hm he
    have e : 1 % m = 0 := congrArg Fin.val he
    rw [Nat.mod_eq_of_lt hm] at e
    contradiction
