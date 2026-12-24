import OMAStatements.S_mo_266447
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

open OMA.S_mo_266447
namespace ScalarProof
variable {D E : RingData} {M : ModData D} {N : ModData E} {n m : Nat}

lemma az (M : ModData D) (x) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

lemma mz (f : M.Carrier → N.Carrier)
    (h : ∀ a b, f (M.add a b) = N.add (f a) (f b)) : f M.zero = N.zero := by
  have t := congrArg (N.add (N.neg (f M.zero))) (h M.zero M.zero)
  rw [M.zero_add, ← N.add_assoc, N.add_left_neg, N.zero_add] at t
  exact t.symm

lemma sz (M : ModData D) (a) : M.smul a M.zero = M.zero :=
  mz (M.smul a) (M.smul_add a)

lemma ms (M : ModData D) (N : ModData E) (f : M.Carrier → N.Carrier)
    (h : ∀ a b, f (M.add a b) = N.add (f a) (f b))
    (n) (u : Fin n → M.Carrier) :
    f (finSum M n u) = finSum N n (fun i => f (u i)) := by
  induction n with
  | zero => exact mz f h
  | succ n ih => simp only [finSum, h, ih]

lemma sc (M : ModData D) {u v : Fin n → M.Carrier} (h : ∀ i, u i = v i) :
    finSum M n u = finSum M n v := congrArg _ (funext h)

lemma sa (M : ModData D) (u v : Fin n → M.Carrier) :
    finSum M n (fun i => M.add (u i) (v i)) = M.add (finSum M n u) (finSum M n v) := by
  induction n with
  | zero => exact (M.zero_add _).symm
  | succ n ih =>
    simp only [finSum, ih]
    have swap (a b c d) : M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
      rw [M.add_assoc, ← M.add_assoc b, M.add_comm b c, M.add_assoc, M.add_assoc]
    exact swap _ _ _ _

abbrev mon (M : ModData D) : AddCommMonoid M.Carrier where
  add := M.add
  zero := M.zero
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  zero_add := M.zero_add
  add_zero := az M
  nsmul := @nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl

lemma fs (M : ModData D) (u : Fin n → M.Carrier) :
    letI := mon M
    finSum M n u = ∑ i, u i := by
  let inst := mon M
  induction n with
  | zero => exact (Finset.sum_empty).symm
  | succ n ih =>
    rw [finSum, ih, Fin.sum_univ_castSucc]
    rfl

lemma flat (M : ModData D) (u : Fin n → Fin m → M.Carrier) :
    finSum M (n*m) (fun k => u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
    finSum M n (fun i => finSum M m (u i)) := by
  let inst := mon M
  simp only [fs]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv]
  simp

lemma both {X : Type} (M : ModData D) (u v : Fin n → X) (f : X → M.Carrier) :
    finSum M (n+n) (fun k => f (Sum.elim u v (finSumFinEquiv.symm k))) =
    M.add (finSum M n (fun i => f (u i))) (finSum M n (fun i => f (v i))) := by
  let inst := mon M
  simp only [fs]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  rfl

lemma mn (M : ModData D) (N : ModData E) (f : M.Carrier → N.Carrier)
    (h : ∀ a b, f (M.add a b) = N.add (f a) (f b)) (x) :
    f (M.neg x) = N.neg (f x) := by
  have t := congrArg (fun y => N.add y (N.neg (f x))) (h (M.neg x) x)
  rw [M.add_left_neg, mz f h, N.zero_add, N.add_assoc, N.add_comm (f x),
    N.add_left_neg, az] at t
  exact t.symm

lemma sn (M : ModData D) (u : Fin n → M.Carrier) :
    finSum M n (fun i => M.neg (u i)) = M.neg (finSum M n u) := by
  apply Eq.symm
  apply ms M M M.neg
  intro a b
  have e : ∀ x, M.smul (D.neg D.one) x = M.neg x := fun x => by
    rw [mn (regMod D) M (fun r => M.smul r x) (fun _ _ => M.add_smul _ _ x), M.one_smul]
  simp only [← e, M.smul_add]

variable {R : CommRingData} (A : RAlgebra R)
abbrev AR := restrictMod A (regMod A.ring)

lemma tensorEq (inj : IsAzumaya A) (u v w t : Fin n → A.ring.Carrier)
    (h : ∀ z, finSum (regMod A.ring) n (fun i => A.ring.mul (A.ring.mul (u i) z) (v i)) =
      finSum (regMod A.ring) n (fun i => A.ring.mul (A.ring.mul (w i) z) (t i)))
    (N : ModData R.toRingData) (B : RBilinear A N) :
    finSum N n (fun i => B.fn (u i) (v i)) = finSum N n (fun i => B.fn (w i) (t i)) := by
  let D := A.ring
  let p := fun i => (u i, v i)
  let q := fun i => (D.neg (w i), t i)
  let l := fun k : Fin (n+n) => Sum.elim p q (finSumFinEquiv.symm k)
  have e := inj.2.2.2 (n+n) (fun k => (l k).1) (fun k => (l k).2)
  have e' := e (by
    intro z
    rw [both (regMod D) p q (fun a => D.mul (D.mul a.1 z) a.2)]
    have neg (a b : D.Carrier) : D.mul (D.neg a) b = D.neg (D.mul a b) :=
      mn (regMod D) (regMod D) (fun x => D.mul x b) (fun _ _ => D.right_distrib _ _ b) a
    dsimp only [p,q]
    simp only [neg]
    rw [sn (regMod D), h z]
    exact (D.add_comm _ _).trans (D.add_left_neg _)) N B
  rw [both N p q (fun a => B.fn a.1 a.2)] at e'
  have neg (a b : D.Carrier) : B.fn (D.neg a) b = N.neg (B.fn a b) :=
    mn (AR A) N (fun x => B.fn x b) (fun _ _ => B.map_add_left _ _ b) a
  dsimp only [p,q] at e'
  simp only [neg, sn] at e'
  have s := congrArg (fun x => N.add x (finSum N n (fun i => B.fn (w i) (t i)))) e'
  rwa [N.add_assoc, N.add_left_neg, az, N.zero_add] at s

lemma azum (h : IsAzumaya A) : IsSeparable A := by
  obtain ⟨m,q,g,hq⟩ := h.2.1
  let f := fun z => finSum (regMod R.toRingData) m (fun j => (g j).fn (A.ring.mul z (q j)))
  let α : ModHom (AR A) (AR A) := {
    fn := fun z => A.algMap (f z)
    map_add := by
      intro a b
      change A.algMap (f (A.ring.add a b)) = A.ring.add (A.algMap (f a)) (A.algMap (f b))
      rw [← A.map_add]
      apply congrArg A.algMap
      unfold f
      refine Eq.trans ?_ (sa (regMod R.toRingData) _ _)
      apply sc
      intro i
      rw [A.ring.right_distrib]
      exact (g i).map_add _ _
    map_smul := by
      intro r a
      change A.algMap (f (A.ring.mul (A.algMap r) a)) = A.ring.mul (A.algMap r) (A.algMap (f a))
      rw [← A.map_mul]
      apply congrArg A.algMap
      unfold f
      rw [ms (regMod R.toRingData) (regMod R.toRingData) (R.mul r) (R.left_distrib r)]
      apply sc
      intro i
      rw [A.ring.mul_assoc]
      exact (g i).map_smul _ _ }
  obtain ⟨s,u,v,hu⟩ := h.2.2.1 α
  refine ⟨s,u,v,?_,fun N B a => tensorEq A h (fun i => A.ring.mul a (u i)) v u
    (fun i => A.ring.mul (v i) a) ?_ N B⟩
  · have e := hu A.ring.one
    simp only [A.ring.mul_one, α, f, A.ring.one_mul, hq, A.map_one] at e
    exact e
  intro z
  have e := A.map_central (f z) a
  change A.ring.mul (α.fn z) a = A.ring.mul a (α.fn z) at e
  rw [← hu, ms (regMod A.ring) (regMod A.ring) (fun x => A.ring.mul x a)
    (fun x y => A.ring.right_distrib x y a),
    ms (regMod A.ring) (regMod A.ring) (A.ring.mul a) (A.ring.left_distrib a)] at e
  simp only [A.ring.mul_assoc] at e ⊢
  exact e.symm

structure Sep where
  r : Nat
  x : Fin r → A.ring.Carrier
  y : Fin r → A.ring.Carrier
  unit : finSum (regMod A.ring) r (fun i => A.ring.mul (x i) (y i)) = A.ring.one
  bal : ∀ (N : ModData R.toRingData) (B : RBilinear A N) (a),
    finSum N r (fun i => B.fn (A.ring.mul a (x i)) (y i)) =
    finSum N r (fun i => B.fn (x i) (A.ring.mul (y i) a))

variable {A} (s : Sep A) {U V : ModData A.ring}

lemma rs (A : RAlgebra R) (U : ModData A.ring) (u : Fin n → U.Carrier) :
    finSum (restrictMod A U) n u = finSum U n u :=
  ms U (restrictMod A U) id (fun _ _ => rfl) n u |>.symm

lemma central (U : ModData A.ring) (a r x) :
    U.smul a (U.smul (A.algMap r) x) = U.smul (A.algMap r) (U.smul a x) := by
  rw [← U.mul_smul, ← U.mul_smul, A.map_central]

def avg (s : Sep A) (f : ModHom (restrictMod A U) (restrictMod A V)) : ModHom U V where
  fn z := finSum V s.r (fun i => V.smul (s.x i) (f.fn (U.smul (s.y i) z)))
  map_add a b := by
    have e (x y) : f.fn (U.add x y) = V.add (f.fn x) (f.fn y) := f.map_add x y
    simp only [U.smul_add, e, V.smul_add, sa]
  map_smul a z := by
    let B : RBilinear A (restrictMod A V) := {
      fn x y := V.smul x (f.fn (U.smul y z))
      map_add_left := fun _ _ _ => V.add_smul _ _ _
      map_add_right := by
        intro x y w
        rw [U.add_smul, f.map_add, V.smul_add]
      map_smul_left := fun _ _ _ => V.mul_smul _ _ _
      map_smul_right := by
        intro r x y
        rw [U.mul_smul, f.map_smul, central V] }
    have e := s.bal _ B a
    rw [rs, rs] at e
    dsimp only [B] at e
    simp only [V.mul_smul, U.mul_smul] at e
    rw [ms V V (V.smul a) (V.smul_add a)]
    exact e.symm

lemma fixAvg (s : Sep A) (U : ModData A.ring) (z : U.Carrier) :
    finSum U s.r (fun i => U.smul (s.x i) (U.smul (s.y i) z)) = z := by
  simp only [← U.mul_smul]
  rw [← ms (regMod A.ring) U (fun a => U.smul a z) (fun _ _ => U.add_smul _ _ z),
    s.unit, U.one_smul]

lemma swapSum (M : ModData D) (f : Fin n → Fin m → M.Carrier) :
    finSum M n (fun i => finSum M m (f i)) =
    finSum M m (fun j => finSum M n (fun i => f i j)) := by
  let inst := mon M
  simp only [fs]
  exact Finset.sum_comm

lemma fg (h : IsFGProjective (AR A)) (s : Sep A) (U : ModData A.ring) :
    IsFGProjective U ↔ IsFGProjective (restrictMod A U) := by
  constructor
  · obtain ⟨n,u,l,e⟩ := h
    rintro ⟨m,v,k,d⟩
    let b := fun i j => U.smul (u j) (v i)
    let p := fun i j => (show ModHom (restrictMod A U) (regMod R.toRingData) from {
      fn x := (l j).fn ((k i).fn x)
      map_add x y := by rw [(k i).map_add, (l j).map_add]
      map_smul r x := by rw [(k i).map_smul]; exact (l j).map_smul _ _ })
    refine ⟨m*n,fun a => b (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2,
      fun a => p (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2,fun x => ?_⟩
    rw [flat (restrictMod A U) (fun i j => (restrictMod A U).smul ((p i j).fn x) (b i j)), rs]
    refine Eq.trans (sc U ?_) (d x)
    intro i
    rw [rs]
    have t := congrArg (fun a => U.smul a (v i)) (e ((k i).fn x))
    rw [ms (AR A) U (fun a => U.smul a (v i)) (fun _ _ => U.add_smul _ _ _)] at t
    simp only [U.mul_smul, restrictMod, regMod, AR] at t
    exact t
  · rintro ⟨n,u,l,e⟩
    let p := fun i => (show ModHom (restrictMod A U) (AR A) from {
      fn x := A.algMap ((l i).fn x)
      map_add x y := by rw [(l i).map_add]; exact A.map_add _ _
      map_smul r x := by rw [(l i).map_smul]; exact A.map_mul _ _ })
    refine ⟨n,u,fun i => avg s (p i),fun x => ?_⟩
    dsimp only [avg,p]
    have sm (v : U.Carrier) (w : Fin s.r → A.ring.Carrier) :
        U.smul (finSum (regMod A.ring) s.r w) v = finSum U s.r (fun j => U.smul (w j) v) :=
      ms (regMod A.ring) U (fun a => U.smul a v) (fun _ _ => U.add_smul _ _ _) _ _
    simp only [sm, U.mul_smul]
    rw [swapSum]
    refine Eq.trans (sc U ?_) (fixAvg s U x)
    intro j
    rw [← ms U U (U.smul (s.x j)) (U.smul_add _)]
    apply congrArg
    rw [← rs A]
    exact e _

variable {P Q : ModData R.toRingData}

lemma hext {f g : (homMod A P).Carrier} (h : ∀ a, f.fn a = g.fn a) : f = g := by
  cases f
  cases g
  congr 1
  exact funext h

def ev (A : RAlgebra R) (P : ModData R.toRingData) (a : A.ring.Carrier) :
    ModHom (restrictMod A (homMod A P)) P where
  fn f := f.fn a
  map_add _ _ := rfl
  map_smul r f := by
    change f.fn (A.ring.mul a (A.algMap r)) = _
    rw [← A.map_central]
    exact f.map_smul r a

def rank (l : ModHom (AR A) (regMod R.toRingData)) (P : ModData R.toRingData) :
    ModHom P (restrictMod A (homMod A P)) where
  fn x := {
    fn a := P.smul (l.fn a) x
    map_add a b := by rw [l.map_add]; exact P.add_smul _ _ _
    map_smul r a := by rw [l.map_smul]; exact P.mul_smul _ _ _ }
  map_add x y := hext fun a => P.smul_add _ _ _
  map_smul r x := hext fun a => by
    change P.smul (l.fn a) (P.smul r x) = P.smul (l.fn (A.ring.mul a (A.algMap r))) x
    rw [← P.mul_smul, R.mul_comm, ← A.map_central]
    exact congrArg (fun z => P.smul z x) (l.map_smul r a).symm

variable (l : Fin n → ModHom (AR A) (regMod R.toRingData))

def liftF (P : ModData R.toRingData) (v : Fin n → P.Carrier) : (homMod A P).Carrier :=
  finSum (restrictMod A (homMod A P)) n (fun i => (rank (l i) P).fn (v i))

lemma evalLift (P : ModData R.toRingData) (v : Fin n → P.Carrier) (a) :
    (liftF l P v).fn a = finSum P n (fun i => P.smul ((l i).fn a) (v i)) :=
  ms _ P (ev A P a).fn (ev A P a).map_add _ _

lemma expandF (u : Fin n → A.ring.Carrier)
    (e : ∀ a, finSum (AR A) n (fun i => (AR A).smul ((l i).fn a) (u i)) = a)
    (P : ModData R.toRingData) (f : (homMod A P).Carrier) :
    liftF l P (fun i => f.fn (u i)) = f := by
  apply hext
  intro a
  rw [evalLift]
  have t := congrArg f.fn (e a)
  rw [ms (AR A) P f.fn f.map_add] at t
  simp only [f.map_smul] at t
  exact t

lemma homFG (h : IsFGProjective (AR A)) (s : Sep A) (hp : IsFGProjective P) :
    IsFGProjective (homMod A P) := by
  apply (fg h s _).mpr
  obtain ⟨n,u,l,e⟩ := h
  obtain ⟨m,v,k,d⟩ := hp
  let T := restrictMod A (homMod A P)
  let b := fun i j => (rank (l i) P).fn (v j)
  let p := fun i j => (show ModHom T (regMod R.toRingData) from {
    fn f := (k j).fn ((ev A P (u i)).fn f)
    map_add x y := by rw [(ev A P _).map_add, (k j).map_add]
    map_smul r x := by rw [(ev A P _).map_smul, (k j).map_smul] })
  refine ⟨n*m,fun a => b (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2,
    fun a => p (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2,fun x => ?_⟩
  rw [flat T (fun i j => T.smul ((p i j).fn x) (b i j))]
  refine Eq.trans (sc T ?_) (expandF l u e P x)
  intro i
  have t := congrArg (rank (l i) P).fn (d (x.fn (u i)))
  rw [ms P T _ (rank (l i) P).map_add] at t
  simp only [ModHom.map_smul] at t
  exact t

lemma trEv (A : RAlgebra R) (X : _root_.OMA.S_mo_266447.ChainComplex R.toRingData)
    {i j : Int} (e : i = j) (v : (homMod A (X.obj i)).Carrier) (a) :
    (cast (congrArg (fun k => (homMod A (X.obj k)).Carrier) e) v).fn a =
    cast (congrArg (fun k => (X.obj k).Carrier) e) (v.fn a) := by
  subst j
  rfl

lemma trSum (X : OMA.S_mo_266447.ChainComplex D) {i j : Int} (e : i = j)
    (w : Fin n → (X.obj i).Carrier) (a : Fin n → D.Carrier) :
    cast (congrArg (fun k => (X.obj k).Carrier) e)
      (finSum (X.obj i) n (fun k => (X.obj i).smul (a k) (w k))) =
    finSum (X.obj j) n (fun k => (X.obj j).smul (a k)
      (cast (congrArg (fun k => (X.obj k).Carrier) e) (w k))) := by
  subst j
  rfl

variable {X Y : OMA.S_mo_266447.ChainComplex R.toRingData}

lemma linSum {L : ModData D} (f : ModHom M L) (a : Fin n → D.Carrier)
    (w : Fin n → M.Carrier) :
    f.fn (finSum M n (fun i => M.smul (a i) (w i))) =
      finSum L n (fun i => L.smul (a i) (f.fn (w i))) := by
  rw [ms M L _ f.map_add]
  simp only [f.map_smul]

lemma sumZero (M : ModData D) (n) : finSum M n (fun _ => M.zero) = M.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, M.zero_add]

def bd (X : OMA.S_mo_266447.ChainComplex D) (k : Int) (b : (X.obj (k+1)).Carrier) :
    (X.obj k).Carrier :=
  cast (by rw [Int.add_sub_cancel]) ((X.d (k+1)).fn b)

lemma bdEv (A : RAlgebra R) (k) (b : (homMod A (X.obj (k+1))).Carrier) (a) :
    (bd (homComplex A X) k b).fn a = bd X k (b.fn a) :=
  trEv A X (Int.add_sub_cancel k 1) _ a

lemma bdLift (X : OMA.S_mo_266447.ChainComplex R.toRingData) (k)
    (v : Fin n → (X.obj (k+1)).Carrier) (a) :
    (bd (homComplex A X) k (liftF l _ v)).fn a =
      finSum (X.obj k) n (fun i => (X.obj k).smul ((l i).fn a) (bd X k (v i))) := by
  rw [bdEv, evalLift]
  unfold bd
  rw [linSum]
  exact trSum X (Int.add_sub_cancel k 1) _ _

lemma quasi (h : IsFGProjective (AR A)) (g : ChainMap X Y) (hg : IsQuasiIso g) :
    IsQuasiIso (homChainMap A g) := by
  obtain ⟨n,u,l,e⟩ := h
  intro k
  have cyc (Z : OMA.S_mo_266447.ChainComplex R.toRingData)
      (v : Fin n → (Z.obj k).Carrier)
      (hv : ∀ i, (Z.d k).fn (v i) = (Z.obj (k-1)).zero) :
      ((homComplex A Z).d k).fn (liftF l _ v) = (homMod A (Z.obj (k-1))).zero := by
    apply hext
    intro a
    change (Z.d k).fn ((liftF l _ v).fn a) = (Z.obj (k-1)).zero
    rw [evalLift, linSum]
    simp only [hv, sz, sumZero]
  have ex (Z : OMA.S_mo_266447.ChainComplex R.toRingData)
      (f : (homMod A (Z.obj k)).Carrier) (a) :
      finSum (Z.obj k) n (fun i => (Z.obj k).smul ((l i).fn a) (f.fn (u i))) = f.fn a := by
    rw [← evalLift l, expandF l u e]
  constructor
  · intro z hz
    have H := fun i => (hg k).1 (z.fn (u i))
      (congrArg (fun t : (homMod A (Y.obj (k-1))).Carrier => t.fn (u i)) hz)
    choose x b hx hb using H
    refine ⟨liftF l _ x, liftF l _ b, cyc X x hx, hext fun a => ?_⟩
    change (Y.obj k).add ((g.f k).fn ((liftF l _ x).fn a)) ((Y.obj k).neg (z.fn a)) =
      (bd (homComplex A Y) k (liftF l _ b)).fn a
    rw [bdLift, evalLift, linSum]
    have eq (i) : bd Y k (b i) = (Y.obj k).add ((g.f k).fn (x i)) ((Y.obj k).neg (z.fn (u i))) :=
      (hb i).symm
    simp only [eq, (Y.obj k).smul_add, mn (Y.obj k) (Y.obj k) _ ((Y.obj k).smul_add _),
      sa, sn, ex Y z]
  · intro x b hx hb
    have H (i) := (hg k).2 (x.fn (u i)) (b.fn (u i))
      (congrArg (fun t : (homMod A (X.obj (k-1))).Carrier => t.fn (u i)) hx)
      ((congrArg (fun t : (homMod A (Y.obj k)).Carrier => t.fn (u i)) hb).trans
        (bdEv A k b (u i)))
    choose c hc using H
    refine ⟨liftF l _ c, hext fun a => ?_⟩
    change x.fn a = (bd (homComplex A X) k (liftF l _ c)).fn a
    rw [bdLift]
    refine Eq.trans (ex X x a).symm (sc _ fun i => ?_)
    exact congrArg ((X.obj k).smul _) (hc i)

variable {C B : OMA.S_mo_266447.ChainComplex A.ring}

def avMap (s : Sep A) (f : ChainMap (restrictComplex A C) (restrictComplex A B)) :
    ChainMap C B where
  f k := avg s (f.f k)
  comm k x := by
    dsimp only [avg]
    rw [linSum]
    apply sc
    intro i
    rw [← (C.d k).map_smul]
    exact congrArg ((B.obj (k-1)).smul _) (f.comm _ _)

def eta (A : RAlgebra R) (C : OMA.S_mo_266447.ChainComplex A.ring) :
    ChainMap C (homComplex A (restrictComplex A C)) where
  f k := {
    fn x := {
      fn a := (C.obj k).smul a x
      map_add _ _ := (C.obj k).add_smul _ _ _
      map_smul _ _ := (C.obj k).mul_smul _ _ _ }
    map_add x y := hext fun a => (C.obj k).smul_add _ _ _
    map_smul a x := hext fun b => ((C.obj k).mul_smul b a x).symm }
  comm k x := hext fun a => (C.d k).map_smul _ _

def rho (s : Sep A) (C : OMA.S_mo_266447.ChainComplex A.ring) :
    ChainMap (homComplex A (restrictComplex A C)) C :=
  avMap s { f := fun k => ev A (restrictMod A (C.obj k)) A.ring.one
            comm := fun _ _ => rfl }

lemma retractF (s : Sep A) (C : OMA.S_mo_266447.ChainComplex A.ring) (k) (x) :
    ((rho s C).f k).fn (((eta A C).f k).fn x) = x := by
  change finSum (C.obj k) s.r (fun i => (C.obj k).smul (s.x i)
    ((C.obj k).smul (A.ring.mul A.ring.one (s.y i)) x)) = x
  simp only [A.ring.one_mul, fixAvg]

lemma avHom (s : Sep A) (f : ChainMap C B)
    (g : ChainMap (restrictComplex A C) (restrictComplex A B))
    (h : ChainHomotopy (restrictChainMap A f) g) :
    Nonempty (ChainHomotopy f (avMap s g)) := by
  refine ⟨⟨fun k => avg s (h.h k), fun k x => ?_⟩⟩
  let T := B.obj k
  let v := fun i => (C.obj k).smul (s.y i) x
  have H := congrArg (fun w : Fin s.r → T.Carrier =>
    finSum T s.r (fun i => T.smul (s.x i) (w i))) (funext fun i => h.homotopy k (v i))
  change finSum T s.r (fun i => T.smul (s.x i)
    (T.add ((f.f k).fn (v i)) (T.neg ((g.f k).fn (v i))))) =
    finSum T s.r (fun i => T.smul (s.x i) (T.add
      (bd B k ((h.h k).fn (v i)))
      (cast (by rw [Int.sub_add_cancel]; rfl) ((h.h (k-1)).fn ((C.d k).fn (v i)))))) at H
  have neg (a z) : T.smul a (T.neg z) = T.neg (T.smul a z) :=
    mn T T _ (T.smul_add a) z
  unfold T at H neg
  simp only [(B.obj k).smul_add, sa, v, (f.f k).map_smul, (C.d k).map_smul, fixAvg] at H
  dsimp only [avMap, avg]
  rw [linSum, trSum B (Int.add_sub_cancel k 1), trSum B (Int.sub_add_cancel k 1)]
  refine Eq.trans (congrArg ((B.obj k).add ((f.f k).fn x)) ?_) H
  refine Eq.trans (sn (B.obj k) _).symm (sc _ fun i => ?_)
  exact (neg _ _).symm

variable {I : Type}

def pr (F : I → ModData D) (i : I) : ModHom (directSumMod I F) (F i) where
  fn x := x.val i
  map_add _ _ := rfl
  map_smul _ _ := rfl

lemma reflectK (s : Sep A) (hc : IsCompactInK (restrictComplex A C)) : IsCompactInK C := by
  intro I F f
  obtain ⟨S,g,hg,⟨h⟩⟩ := hc I (fun i => restrictComplex A (F i)) (restrictChainMap A f)
  let B := directSumComplex I F
  let g' : ChainMap (restrictComplex A C) (restrictComplex A B) := g
  refine ⟨S,avMap s g',?_,avHom s f g' h⟩
  intro k x i hi
  let p := pr (fun j => (F j).obj k) i
  change p.fn (finSum (B.obj k) s.r (fun j => (B.obj k).smul (s.x j)
    ((g'.f k).fn ((C.obj k).smul (s.y j) x)))) = _
  refine Eq.trans (linSum p s.x (fun j => (g'.f k).fn ((C.obj k).smul (s.y j) x))) ?_
  refine Eq.trans (sc _ fun j => ?_) (sumZero _ _)
  have e : p.fn ((g'.f k).fn ((C.obj k).smul (s.y j) x)) = ((F i).obj k).zero :=
    hg _ _ _ hi
  rw [e, sz]

def adj (A : RAlgebra R) {U : ModData A.ring} {F : I → ModData R.toRingData}
    (f : ModHom (restrictMod A U) (directSumMod I F)) (i : I) (x : U.Carrier) :
    (homMod A (F i)).Carrier where
  fn a := (f.fn (U.smul a x)).val i
  map_add a b := by
    rw [U.add_smul]
    exact congrArg (pr F i).fn (f.map_add _ _)
  map_smul r a := by
    rw [U.mul_smul]
    exact congrArg (pr F i).fn (f.map_smul r _)

def pack (h : IsFGProjective (AR A)) {F : I → ModData R.toRingData}
    (f : ModHom (restrictMod A U) (directSumMod I F)) :
    ModHom U (directSumMod I (fun i => homMod A (F i))) where
  fn x := ⟨fun i => adj A f i x, by
    obtain ⟨n,u,l,e⟩ := h
    choose S hs using fun j => (f.fn (U.smul (u j) x)).property
    refine ⟨(List.ofFn S).flatten, fun i hi => ?_⟩
    have z (j) : (adj A f i x).fn (u j) = (F i).zero :=
      hs j i (fun t => hi (List.mem_flatten.mpr ⟨S j,List.mem_ofFn.mpr ⟨j,rfl⟩,t⟩))
    refine Eq.trans (expandF l u e (F i) (adj A f i x)).symm (hext fun a => ?_)
    rw [evalLift]
    simp only [z, sz, sumZero]
    rfl⟩
  map_add x y := Subtype.ext (funext fun i => hext fun a => by
    change (f.fn (U.smul a (U.add x y))).val i = _
    rw [U.smul_add]
    exact congrArg (pr F i).fn (f.map_add _ _))
  map_smul a x := Subtype.ext (funext fun i => hext fun b => by
    change (f.fn (U.smul b (U.smul a x))).val i = _
    rw [← U.mul_smul]
    rfl)

def unpack (A : RAlgebra R) (F : I → ModData R.toRingData) :
    ModHom (restrictMod A (directSumMod I (fun i => homMod A (F i)))) (directSumMod I F) where
  fn x := ⟨fun i => (x.val i).fn A.ring.one, by
    obtain ⟨S,hS⟩ := x.property
    exact ⟨S, fun i hi => congrArg (ev A (F i) A.ring.one).fn (hS i hi)⟩⟩
  map_add _ _ := rfl
  map_smul r x := Subtype.ext (funext fun i =>
    (ev A (F i) A.ring.one).map_smul r (x.val i))

def down (A : RAlgebra R) {U : ModData A.ring} (F : I → ModData R.toRingData)
    (f : ModHom U (directSumMod I (fun i => homMod A (F i)))) :
    ModHom (restrictMod A U) (directSumMod I F) where
  fn x := (unpack A F).fn (f.fn x)
  map_add x y := by rw [f.map_add]; rfl
  map_smul r x := by rw [f.map_smul]; exact (unpack A F).map_smul r _

lemma trDown (A : RAlgebra R) (F : I → OMA.S_mo_266447.ChainComplex R.toRingData)
    {i j : Int} (e : i = j)
    (v : (directSumComplex I (fun t => homComplex A (F t))).obj i |>.Carrier) :
    (unpack A (fun t => (F t).obj j)).fn
      (cast (congrArg (fun k => ((directSumComplex I (fun t => homComplex A (F t))).obj k).Carrier) e) v) =
    cast (congrArg (fun k => ((directSumComplex I F).obj k).Carrier) e)
      ((unpack A (fun t => (F t).obj i)).fn v) := by
  subst j
  rfl

lemma preserveK (h : IsFGProjective (AR A)) (hc : IsCompactInK C) :
    IsCompactInK (restrictComplex A C) := by
  intro I F f
  let G := fun i => homComplex A (F i)
  let L : ChainMap C (directSumComplex I G) := {
    f k := pack h (U := C.obj k) (F := fun i => (F i).obj k) (f.f k)
    comm k x := Subtype.ext (funext fun i => hext fun a => by
      have t := f.comm k ((C.obj k).smul a x)
      change _ = (f.f (k-1)).fn ((C.d k).fn ((C.obj k).smul a x)) at t
      rw [(C.d k).map_smul] at t
      exact congrArg (pr (fun j => (F j).obj (k-1)) i).fn t) }
  obtain ⟨S,g,hg,⟨H⟩⟩ := hc I G L
  let p := fun k => unpack A (fun i => (F i).obj k)
  let d : ChainMap (restrictComplex A C) (directSumComplex I F) := {
    f k := down A (fun i => (F i).obj k) (g.f k)
    comm k x := congrArg (p (k-1)).fn (g.comm k x) }
  refine ⟨S,d,fun k x i hi => congrArg (ev A ((F i).obj k) A.ring.one).fn (hg k x i hi),
    ⟨⟨fun k => down A (fun i => (F i).obj (k+1)) (H.h k), ?_⟩⟩⟩
  intro k x
  have t := congrArg (p k).fn (H.homotopy k x)
  have e : (p k).fn ((L.f k).fn x) = (f.f k).fn x := by
    change (f.f k).fn ((C.obj k).smul A.ring.one x) = _
    exact congrArg (f.f k).fn ((C.obj k).one_smul x)
  have add (a b) : (p k).fn (((directSumComplex I G).obj k).add a b) =
      ((directSumComplex I F).obj k).add ((p k).fn a) ((p k).fn b) := rfl
  rw [add, add, e] at t
  exact t.trans (congrArg₂ ((directSumComplex I F).obj k).add
    (trDown A F (Int.add_sub_cancel k 1) (((directSumComplex I G).d (k+1)).fn ((H.h k).fn x)))
    (trDown A F (Int.sub_add_cancel k 1) ((H.h (k-1)).fn ((C.d k).fn x))))

end ScalarProof

open ScalarProof

theorem OMA.solution : type_of% @OMA.S_mo_266447.main := by
  refine ⟨fun _ A h => ⟨h.1, azum A h⟩, ?_, ?_, ?_⟩
  · rintro R A h ⟨r,x,y,u,b⟩
    exact fg (A := A) h ⟨r,x,y,u,b⟩
  · rintro R A h ⟨r,x,y,u,b⟩
    let s : Sep A := ⟨r,x,y,u,b⟩
    refine ⟨fun _ _ _ => Iff.rfl, ?_, fun C => ⟨eta A C,rho s C,retractF s C⟩,
      fun _ _ g => quasi (A := A) h g, ?_⟩
    · intro C
      exact ⟨fun t => ⟨t.1, fun k => (fg h s (C.obj k)).mp (t.2 k)⟩,
        fun t => ⟨t.1, fun k => (fg h s (C.obj k)).mpr (t.2 k)⟩⟩
    · rintro Q ⟨⟨a,c,d⟩,p⟩
      exact ⟨⟨a,c,fun k hk f => hext (A := A) (P := Q.obj k) fun z => d k hk (f.fn z)⟩,
        fun k => homFG h s (p k)⟩
  · rintro R A h ⟨r,x,y,u,b⟩ C
    exact ⟨preserveK (A := A) h, reflectK (A := A) ⟨r,x,y,u,b⟩⟩
