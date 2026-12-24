import OMAStatements.S_mo_487159
import Mathlib

-- Problem: mo-487159
-- Upstream: https://mathoverflow.net/questions/487159
-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_487159
open OMA.S_mo_487159
variable {k : Type} [Field k] {U V W : VecSpace k}

lemma mz (f : LinMap U V) : f.fn U.zero = V.zero := by
  have h := f.map_add U.zero U.zero
  rw [U.zero_add] at h
  have t := congrArg (V.add (V.neg (f.fn U.zero))) h
  rw [← V.add_assoc, V.neg_add_cancel, V.zero_add] at t
  exact t.symm

lemma mn (f : LinMap U V) (x) : f.fn (U.neg x) = V.neg (f.fn x) := by
  calc
    _ = V.add (f.fn (U.neg x)) (V.add (f.fn x) (V.neg (f.fn x))) := by
      rw [V.add_comm (f.fn x), V.neg_add_cancel, V.add_zero]
    _ = _ := by rw [← V.add_assoc, ← f.map_add, U.neg_add_cancel, mz, V.zero_add]

lemma cancel (V : VecSpace k) (x y) : V.add (V.add x (V.neg y)) y = x := by
  rw [V.add_assoc, V.neg_add_cancel, V.add_zero]

lemma poly (f : LinMap U V) (z : LinMap U U) (w : LinMap V V)
    (h : ∀ x, f.fn (z.fn x) = w.fn (f.fn x)) (l : List k) (x) :
    f.fn ((linEvalPoly z l).fn x) = (linEvalPoly w l).fn (f.fn x) := by
  induction l with
  | nil => exact mz f
  | cons c l ih =>
    simp only [linEvalPoly, linAdd, linSmul, linId, linComp, f.map_add, f.map_smul, h, ih]

variable {C : AugChainComplex k} (S : CentralSplittingData C)
def T (n) := linSub (S.z n) (linSmul S.chi (linId (C.C n)))
def R (n) := linPow (T S n) S.m
def E (n) := linComp (linEvalPoly (S.z n) S.b) (linEvalPoly (S.z n) S.q)
def F (n) := linComp (linEvalPoly (S.z n) S.a) (R S n)
lemma splitE (n x) : (C.C n).add ((F S n).fn x) ((E S n).fn x) = x := S.bezout n x

lemma rp (n l x) : (R S n).fn ((linEvalPoly (S.z n) l).fn x) =
    (linEvalPoly (S.z n) l).fn ((R S n).fn x) := by
  apply poly
  unfold R
  induction S.m with
  | zero => intro; rfl
  | succ m ih =>
    intro y
    simp only [linPow, linComp, ih]
    simp only [T, linSub, linSmul, linId]
    rw [(S.z n).map_add, mn, (S.z n).map_smul]

lemma re (n x) : (R S n).fn ((E S n).fn x) = (C.C n).zero := by
  have h : (R S n).fn ((linEvalPoly (S.z n) S.q).fn x) = _ := S.annihil n x
  simp only [E, linComp]
  rw [rp, h, mz]

lemma qf (n x) : (linEvalPoly (S.z n) S.q).fn ((F S n).fn x) = (C.C n).zero := by
  let q := linEvalPoly (S.z n) S.q
  have h : ∀ y, q.fn ((S.z n).fn y) = (S.z n).fn (q.fn y) :=
    fun y => (poly (S.z n) _ _ (fun _ => rfl) S.q y).symm
  change q.fn ((linEvalPoly (S.z n) S.a).fn ((R S n).fn x)) = _
  rw [poly q _ _ h, show q.fn ((R S n).fn x) = (C.C n).zero from
    (rp S n S.q x).symm.trans (S.annihil n x), mz]

lemma af (x) : C.aug.fn ((F S 0).fn x) = C.V.zero := by
  have h : ∀ y, C.aug.fn ((T S 0).fn y) = C.V.zero := by
    intro y
    simp only [T, linSub, linSmul, linId, C.aug.map_add, mn, C.aug.map_smul, S.comm_aug]
    rw [C.V.add_comm, C.V.neg_add_cancel]
  have r : C.aug.fn ((R S 0).fn x) = C.V.zero := by
    unfold R
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt S.hm)
    rw [hm, linPow]
    exact h _
  change C.aug.fn ((linEvalPoly (S.z 0) S.a).fn _) = _
  rw [poly C.aug _ (linSmul S.chi (linId C.V)) S.comm_aug, r, mz]

lemma ae (x) : C.aug.fn ((E S 0).fn x) = C.aug.fn x := by
  have t := congrArg C.aug.fn (splitE S 0 x)
  rw [C.aug.map_add, af, C.V.zero_add] at t
  exact t

lemma de (n x) : (C.d n).fn ((E S (n+1)).fn x) = (E S n).fn ((C.d n).fn x) := by
  simp only [E, linComp]
  rw [poly (C.d n) _ (S.z n) (fun y => (S.comm_d n y).symm),
      poly (C.d n) _ (S.z n) (fun y => (S.comm_d n y).symm)]

lemma diff (n x) : (F S n).fn x = (C.C n).add x ((C.C n).neg ((E S n).fn x)) := by
  conv => rhs; lhs; rw [← splitE S n x]
  rw [(C.C n).add_assoc, (C.C n).add_comm ((E S n).fn x), (C.C n).neg_add_cancel,
    (C.C n).add_zero]

lemma df (n x) : (C.d n).fn ((F S (n+1)).fn x) = (F S n).fn ((C.d n).fn x) := by
  rw [diff, diff, (C.d n).map_add, mn, de]

lemma fe (n x) : (F S n).fn ((E S n).fn x) = (C.C n).zero := by
  simp only [F, linComp, re, mz]
lemma ef (n x) : (E S n).fn ((F S n).fn x) = (C.C n).zero := by
  simp only [E, linComp, qf, mz]
lemma ee (n x) : (E S n).fn ((E S n).fn x) = (E S n).fn x := by
  simpa only [fe, (C.C n).zero_add] using splitE S n ((E S n).fn x)
lemma ff (n x) : (F S n).fn ((F S n).fn x) = (F S n).fn x := by
  simpa only [ef, (C.C n).add_zero] using splitE S n ((F S n).fn x)

def fixed (p : LinMap V V) : VecSpace k where
  carrier := {x // p.fn x = x}
  zero := ⟨_, mz p⟩
  add x y := ⟨_, (p.map_add x.val y.val).trans (congrArg₂ V.add x.property y.property)⟩
  neg x := ⟨_, (mn p x.val).trans (congrArg V.neg x.property)⟩
  smul c x := ⟨_, (p.map_smul c x.val).trans (congrArg (V.smul c) x.property)⟩
  add_assoc _ _ _ := Subtype.ext (V.add_assoc _ _ _)
  zero_add _ := Subtype.ext (V.zero_add _)
  add_zero _ := Subtype.ext (V.add_zero _)
  neg_add_cancel _ := Subtype.ext (V.neg_add_cancel _)
  add_comm _ _ := Subtype.ext (V.add_comm _ _)
  smul_add _ _ _ := Subtype.ext (V.smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (V.add_smul _ _ _)
  mul_smul _ _ _ := Subtype.ext (V.mul_smul _ _ _)
  one_smul _ := Subtype.ext (V.one_smul _)

variable (p : ∀ n, LinMap (C.C n) (C.C n))
  (d : ∀ n x, (C.d n).fn ((p (n+1)).fn x) = (p n).fn ((C.d n).fn x))
def sub (dd : ∀ n x, (C.d n).fn ((p (n+1)).fn x) = (p n).fn ((C.d n).fn x)) : AugChainComplex k where
  C n := fixed (p n)
  V := C.V
  aug := ⟨fun x => C.aug.fn x.val, fun _ _ => C.aug.map_add _ _, fun _ _ => C.aug.map_smul _ _⟩
  d n := ⟨fun x => ⟨_, (dd n x.val).symm.trans (congrArg (C.d n).fn x.property)⟩,
    fun _ _ => Subtype.ext ((C.d n).map_add _ _), fun _ _ => Subtype.ext ((C.d n).map_smul _ _)⟩
  d_sq n x := Subtype.ext (C.d_sq n x.val)
  aug_d x := C.aug_d x.val

def inc : ChainMap (sub p d) C where
  f _ := ⟨fun x => x.val, fun _ _ => rfl, fun _ _ => rfl⟩
  fV := linId C.V
  comm_d _ _ := rfl
  comm_aug _ := rfl

def pr (i : ∀ n x, (p n).fn ((p n).fn x) = (p n).fn x)
    (v : LinMap C.V C.V) (a : ∀ x, v.fn (C.aug.fn x) = C.aug.fn ((p 0).fn x)) :
    ChainMap C (sub p d) where
  f n := ⟨fun x => ⟨_, i n x⟩, fun _ _ => Subtype.ext ((p n).map_add _ _),
    fun _ _ => Subtype.ext ((p n).map_smul _ _)⟩
  fV := v
  comm_d n x := Subtype.ext (d n x).symm
  comm_aug := a

lemma part1 :
    (∀ {k : Type} [Field k] (C : AugChainComplex k) (S : CentralSplittingData C),
      ∃ (B A : AugChainComplex k)
        (inclB : ChainMap B C) (projB : ChainMap C B)
        (inclA : ChainMap A C) (projA : ChainMap C A),
        B.V = C.V ∧
        (∀ n x, (projB.f n).fn ((inclB.f n).fn x) = x) ∧
        (∀ n x, (projA.f n).fn ((inclA.f n).fn x) = x) ∧
        (∀ n x, (projA.f n).fn ((inclB.f n).fn x) = (A.C n).zero) ∧
        (∀ n x, (projB.f n).fn ((inclA.f n).fn x) = (B.C n).zero) ∧
        (∀ n x, (C.C n).add ((inclB.f n).fn ((projB.f n).fn x))
          ((inclA.f n).fn ((projA.f n).fn x)) = x) ∧
        (∀ n x, (inclB.f n).fn ((projB.f n).fn x) =
          (linComp (linEvalPoly (S.z n) S.b) (linEvalPoly (S.z n) S.q)).fn x) ∧
        (∀ n x, (linPow (linSub (S.z n) (linSmul S.chi (linId (C.C n)))) S.m).fn
          ((inclB.f n).fn x) = (C.C n).zero) ∧
        (∀ n x, (linEvalPoly (S.z n) S.q).fn ((inclA.f n).fn x) = (C.C n).zero) ∧
        (∀ x, C.aug.fn ((inclB.f 0).fn ((projB.f 0).fn x)) = C.aug.fn x) ∧
        (∀ x, C.aug.fn ((inclA.f 0).fn x) = C.V.zero) ∧
        (IsExactAug C → IsExactAug B ∧ IsAcyclic A) ∧
        (∀ (hA : ∀ n, LinMap (A.C n) (A.C (n + 1))),
          (∀ x, (A.d 0).fn ((hA 0).fn x) = x) →
          (∀ n x, (A.C (n + 1)).add ((A.d (n + 1)).fn ((hA (n + 1)).fn x))
            ((hA n).fn ((A.d n).fn x)) = x) →
          ∃ sdr : ChainSDR C B,
            (∀ n x, (sdr.incl.f n).fn x = (inclB.f n).fn x) ∧
            (∀ n x, (sdr.proj.f n).fn x = (projB.f n).fn x))) := by
  intro k _ C S
  let B := sub (E S) (de S)
  let A := sub (F S) (df S)
  let j := inc (E S) (de S)
  let u := inc (F S) (df S)
  let b := pr (E S) (de S) (ee S) (linId C.V) (fun x => (ae S x).symm)
  let a := pr (F S) (df S) (ff S) (linZero C.V C.V) (fun x => (af S x).symm)
  have ab : ∀ n x, (a.f n).fn ((j.f n).fn x) = (A.C n).zero := by
    intro n x
    exact Subtype.ext ((congrArg (F S n).fn x.property.symm).trans (fe S n x.val))
  have ba : ∀ n x, (b.f n).fn ((u.f n).fn x) = (B.C n).zero := by
    intro n x
    exact Subtype.ext ((congrArg (E S n).fn x.property.symm).trans (ef S n x.val))
  have aa : ∀ x, C.aug.fn ((u.f 0).fn x) = C.V.zero := by
    intro x
    exact (congrArg C.aug.fn x.property.symm).trans (af S x.val)
  refine ⟨B,A,j,b,u,a,rfl,fun _ x => Subtype.ext x.property,fun _ x => Subtype.ext x.property,
    ab,ba,fun n x => ((C.C n).add_comm _ _).trans (splitE S n x),fun _ _ => rfl,
    ?_,?_,ae S,aa,?_,?_⟩
  · intro n x
    exact (congrArg (R S n).fn x.property.symm).trans (re S n x.val)
  · intro n x
    exact (congrArg (linEvalPoly (S.z n) S.q).fn x.property.symm).trans (qf S n x.val)
  · rintro ⟨sur,ex,cy⟩
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · intro v
      obtain ⟨x,h⟩ := sur v
      exact ⟨(b.f 0).fn x,(ae S x).trans h⟩
    · intro x hx
      obtain ⟨y,h⟩ := ex x.val hx
      exact ⟨(b.f 1).fn y,Subtype.ext ((de S 0 y).trans ((congrArg (E S 0).fn h).trans x.property))⟩
    · intro n x hx
      obtain ⟨y,h⟩ := cy n x.val (congrArg (j.f n).fn hx)
      exact ⟨(b.f _).fn y,Subtype.ext ((de S _ y).trans ((congrArg (E S _).fn h).trans x.property))⟩
    · intro x
      obtain ⟨y,h⟩ := ex x.val (aa x)
      exact ⟨(a.f 1).fn y,Subtype.ext ((df S 0 y).trans ((congrArg (F S 0).fn h).trans x.property))⟩
    · intro n x hx
      obtain ⟨y,h⟩ := cy n x.val (congrArg (u.f n).fn hx)
      exact ⟨(a.f _).fn y,Subtype.ext ((df S _ y).trans ((congrArg (F S _).fn h).trans x.property))⟩
  · intro h h0 hs
    refine ⟨⟨j,b,fun n => linComp (u.f _) (linComp (h n) (a.f n)),
      fun _ x => Subtype.ext x.property,?_,?_,?_,?_⟩,fun _ _ => rfl,fun _ _ => rfl⟩
    · intro x
      exact (diff S 0 x).symm.trans (congrArg (u.f 0).fn (h0 ((a.f 0).fn x)).symm)
    · intro n x
      have t := hs n ((a.f (n+1)).fn x)
      rw [← a.comm_d] at t
      exact (diff S _ x).symm.trans (congrArg (u.f _).fn t.symm)
    · intro n x
      simp only [linComp, ab, mz]
    · intro n x
      exact ba _ _

lemma part2 :
    (∀ {k : Type} [Field k] (g : LieAlg k) (M : LieMod g) (x y : g.space.carrier)
        (m : M.space.carrier),
      M.space.add
        (M.space.add (M.act x (M.act y m)) (M.space.neg (M.act y (M.act x m))))
        (M.space.neg (M.act (g.bracket x y) m)) = M.space.zero) := by
  intro k _ g M x y m
  rw [← M.act_bracket, M.space.add_comm, M.space.neg_add_cancel]

def cyc (Q : AugChainComplex k) : ∀ n, (Q.C n).carrier → Prop
  | 0 => fun x => Q.aug.fn x = Q.V.zero
  | n+1 => fun x => (Q.d n).fn x = (Q.C n).zero

def liftC {P Q : AugChainComplex k} (L : ProjectiveLiftData P Q) (n)
    (g : LinMap (P.C (n+1)) (Q.C n)) (h : ∀ x, cyc Q n (g.fn x)) :
    Σ' f : LinMap (P.C (n+1)) (Q.C (n+1)), ∀ x, (Q.d n).fn (f.fn x) = g.fn x := by
  cases n with
  | zero => exact L.lift_d0 _ g h
  | succ n => exact L.lift_d_succ _ n g h

lemma part3 :
    (∀ {k : Type} [Field k] (P Q : AugChainComplex k) (_ : ProjectiveLiftData P Q),
      (∀ (φ : LinMap P.V Q.V),
        ∃ f : ChainMap P Q, ∀ v, f.fV.fn v = φ.fn v) ∧
      (∀ (f g : ChainMap P Q),
        (∀ v, f.fV.fn v = g.fV.fn v) →
        ∃ s : ∀ n, LinMap (P.C n) (Q.C (n + 1)),
          (∀ x, (Q.C 0).add ((f.f 0).fn x) ((Q.C 0).neg ((g.f 0).fn x)) =
            (Q.d 0).fn ((s 0).fn x)) ∧
          (∀ n x, (Q.C (n + 1)).add ((f.f (n + 1)).fn x) ((Q.C (n + 1)).neg ((g.f (n + 1)).fn x)) =
            (Q.C (n + 1)).add ((Q.d (n + 1)).fn ((s (n + 1)).fn x))
              ((s n).fn ((P.d n).fn x))))) := by
  intro k _ P Q L
  constructor
  · intro φ
    let T := fun n => {f : LinMap (P.C n) (Q.C n) // ∀ x, cyc Q n (f.fn ((P.d n).fn x))}
    let z := L.lift_aug (linComp φ P.aug)
    have hz : ∀ x, cyc Q 0 (z.1.fn ((P.d 0).fn x)) := by
      intro x
      exact (z.2 _).trans ((congrArg φ.fn (P.aug_d x)).trans (mz φ))
    let l := fun n (f : T n) => liftC L n (linComp f.val (P.d n)) f.property
    have hl : ∀ n (f : T n) x, cyc Q (n+1) ((l n f).1.fn ((P.d (n+1)).fn x)) := by
      intro n f x
      exact ((l n f).2 _).trans ((congrArg f.val.fn (P.d_sq n x)).trans (mz f.val))
    let r := Nat.rec (motive := T) ⟨z.1,hz⟩ (fun n f => ⟨(l n f).1,hl n f⟩)
    exact ⟨⟨fun n => (r n).val,fun n x => ((l n (r n)).2 x).symm,φ,
      fun x => (z.2 x).symm⟩,fun _ => rfl⟩
  · intro f g h
    let δ := fun n => linSub (f.f n) (g.f n)
    have hd : ∀ n x, (Q.d n).fn ((δ (n+1)).fn x) = (δ n).fn ((P.d n).fn x) := by
      intro n x
      simp only [δ, linSub, (Q.d n).map_add, mn, f.comm_d, g.comm_d]
    have ha : ∀ x, Q.aug.fn ((δ 0).fn x) = Q.V.zero := by
      intro x
      simp only [δ, linSub, Q.aug.map_add, mn, ← f.comm_aug, ← g.comm_aug, h]
      rw [Q.V.add_comm, Q.V.neg_add_cancel]
    let z := L.lift_d0 0 (δ 0) ha
    let T := fun n => {s : LinMap (P.C n) (Q.C (n+1)) //
      ∀ x, (Q.d n).fn (s.fn ((P.d n).fn x)) = (δ n).fn ((P.d n).fn x)}
    let w := fun n (s : T n) => linSub (δ (n+1)) (linComp s.val (P.d n))
    have hw : ∀ n (s : T n) x, (Q.d n).fn ((w n s).fn x) = (Q.C n).zero := by
      intro n s x
      simp only [w, linSub, linComp, (Q.d n).map_add, mn, hd, s.property]
      rw [(Q.C n).add_comm, (Q.C n).neg_add_cancel]
    let l := fun n (s : T n) => L.lift_d_succ _ n (w n s) (hw n s)
    have hl : ∀ n (s : T n) x, (Q.d (n+1)).fn ((l n s).1.fn ((P.d (n+1)).fn x)) =
        (δ (n+1)).fn ((P.d (n+1)).fn x) := by
      intro n s x
      rw [(l n s).2]
      simp only [w, linSub, linComp, P.d_sq, mz]
      have hn := (Q.C (n+1)).neg_add_cancel (Q.C (n+1)).zero
      rw [(Q.C (n+1)).add_zero] at hn
      rw [hn, (Q.C (n+1)).add_zero]
    let r := Nat.rec (motive := T) ⟨z.1,fun x => z.2 _⟩ (fun n s => ⟨(l n s).1,hl n s⟩)
    refine ⟨fun n => (r n).val,fun x => (z.2 x).symm,?_⟩
    intro n x
    change (δ (n+1)).fn x = (Q.C (n+1)).add ((Q.d (n+1)).fn ((l n (r n)).1.fn x)) _
    rw [(l n (r n)).2]
    exact (cancel _ _ _).symm

def vec (k X : Type) [Field k] [AddCommGroup X] [Module k X] : VecSpace k where
  carrier := X
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· • ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul k

abbrev Tr (k : Type) := k × k × k
def br (x y : Tr k) : Tr k :=
  (x.2.1*y.2.2-y.2.1*x.2.2, 2*(x.1*y.2.1-y.1*x.2.1),2*(y.1*x.2.2-x.1*y.2.2))

def sl (k : Type) [Field k] : LieAlg k where
  space := vec k (Tr k)
  bracket := br
  bracket_add_left := by dsimp only [vec,Tr]; intros; ext <;> simp [br] <;> ring
  bracket_add_right := by dsimp only [vec,Tr]; intros; ext <;> simp [br] <;> ring
  bracket_smul_left := by dsimp only [vec,Tr]; intros; ext <;> simp [br] <;> ring
  bracket_smul_right := by dsimp only [vec,Tr]; intros; ext <;> simp [br] <;> ring
  bracket_self := by dsimp only [vec,Tr]; intros; ext <;> simp [br]
  jacobi := by dsimp only [vec,Tr]; intros; ext <;> simp [br] <;> ring

def standard (k : Type) [Field k] : LieMod (sl k) where
  space := vec k (k × k)
  act x v := (x.1*v.1+x.2.1*v.2,x.2.2*v.1-x.1*v.2)
  act_add_left := by dsimp only [sl,vec,Tr]; intros; ext <;> simp <;> ring
  act_add_right := by dsimp only [sl,vec,Tr]; intros; ext <;> simp <;> ring
  act_smul_left := by dsimp only [sl,vec,Tr]; intros; ext <;> simp <;> ring
  act_smul_right := by dsimp only [sl,vec,Tr]; intros; ext <;> simp <;> ring
  act_bracket := by dsimp only [sl,vec,Tr]; intros; ext <;> simp [br] <;> ring

abbrev SeqK (k : Type) := ℕ → k
def prev (v : SeqK k) : SeqK k
  | 0 => 0
  | n+1 => v n

def act (t : k) (x : Tr k) (v : SeqK k) (n : ℕ) :=
  x.1*(t-2*n)*v n + x.2.1*(n+1)*(t-n)*v (n+1) + x.2.2*prev v n

lemma comm (t : k) (x y : Tr k) (v : SeqK k) :
    act t (br x y) v = act t x (act t y v) + -act t y (act t x v) := by
  funext n
  cases n <;> simp [act,prev,br] <;> ring

def ver (t : k) : LieMod (sl k) where
  space := vec k (SeqK k)
  act := act t
  act_add_left := by dsimp only [sl,vec,SeqK,Tr]; intros; funext n; simp [act]; ring
  act_add_right := by dsimp only [sl,vec,SeqK,Tr]; intros; funext n; cases n <;> simp [act,prev] <;> ring
  act_smul_left := by dsimp only [sl,vec,SeqK,Tr]; intros; funext n; simp [act]; ring
  act_smul_right := by dsimp only [sl,vec,SeqK,Tr]; intros; funext n; cases n <;> simp [act,prev] <;> ring
  act_bracket := comm t

def e : Tr k := (0,1,0)
def h : Tr k := (1,0,0)
def f : Tr k := (0,0,1)

lemma cas (t c : k) (hc : t*t+2*t=c) (v : SeqK k) :
    act t h (act t h v) + (1+1 : k) • act t h v +
      ((1+1 : k)*(1+1)) • act t f (act t e v) = c • v := by
  rw [← hc]
  funext n
  cases n <;> simp [act,h,e,f,prev] <;> ring

def levels (X : VecSpace k) : ℕ → VecSpace k
  | 0 | 1 => X
  | _+2 => vec k (Empty → k)

lemma trivialLevel (X : VecSpace k) (n) (x y : (levels X (n+2)).carrier) : x = y := by
  funext i
  exact i.elim

def bd (g : LinMap V V) : ∀ n, LinMap (levels V (n+1)) (levels V n)
  | 0 => g
  | _+1 => linZero _ _

def two (g : LinMap V V) (a : LinMap V W) (ha : ∀ x, a.fn (g.fn x) = W.zero) :
    AugChainComplex k where
  C := levels V
  d := bd g
  V := W
  aug := a
  aug_d := ha
  d_sq n _ := mz (bd g n)

lemma exactTwo (g : LinMap V V) (a : LinMap V W) (ha : ∀ x, a.fn (g.fn x) = W.zero)
    (sur : ∀ v, ∃ x, a.fn x = v) (ex : ∀ x, a.fn x = W.zero → ∃ y, g.fn y = x)
    (inj : ∀ x, g.fn x = V.zero → x = V.zero) : IsExactAug (two g a ha) := by
  refine ⟨sur,ex,?_⟩
  intro n x hx
  refine ⟨(levels V (n+2)).zero,?_⟩
  cases n with
  | zero => exact (inj x hx).symm
  | succ n => exact trivialLevel V n _ _

abbrev X (k : Type) [Field k] := vec k (SeqK k)
abbrev Y (k : Type) [Field k] := vec k (k × k)
abbrev Z (k : Type) [Field k] := vec k (SeqK k × SeqK k)

def sh : LinMap (X k) (X k) where
  fn v := prev (prev v)
  map_add := by
    intro x y
    funext n
    match n with
    | 0 | 1 => exact (zero_add (0 : k)).symm
    | _+2 => rfl
  map_smul := by
    intro c x
    funext n
    match n with
    | 0 | 1 => exact (mul_zero c).symm
    | _+2 => rfl

def aug : LinMap (X k) (Y k) := ⟨fun x => (x 0,x 1),fun _ _ => rfl,fun _ _ => rfl⟩
def bigD : LinMap (Z k) (Z k) :=
  ⟨fun x => (sh.fn x.1,x.2),fun x y => Prod.ext (sh.map_add x.1 y.1) rfl,
    fun c x => Prod.ext (sh.map_smul c x.1) rfl⟩
def fstL : LinMap (Z k) (X k) := ⟨Prod.fst,fun _ _ => rfl,fun _ _ => rfl⟩
def small (k : Type) [Field k] := two (sh (k := k)) aug (fun _ => rfl)
def big (k : Type) [Field k] := two (bigD (k := k)) (linComp aug fstL) (fun _ => rfl)
def extra (k : Type) [Field k] := two (linId (X k)) (linZero _ (X k)) (fun _ => rfl)

lemma onto (v : (Y k).carrier) : ∃ x, aug.fn x = v :=
  ⟨fun n => if n = 0 then v.1 else v.2,rfl⟩
lemma ker (x : (X k).carrier) (hx : aug.fn x = (Y k).zero) : ∃ y, sh.fn y = x := by
  refine ⟨fun n => x (n+2),?_⟩
  funext n
  match n with
  | 0 => exact (congrArg Prod.fst hx).symm
  | 1 => exact (congrArg Prod.snd hx).symm
  | _+2 => rfl
lemma inject (x : (X k).carrier) (hx : sh.fn x = (X k).zero) : x = (X k).zero :=
  funext fun n => congrFun hx (n+2)

def both (g : LinMap V W) : ∀ n, LinMap (levels V n) (levels W n)
  | 0 | 1 => g
  | _+2 => linZero _ _

def leftL : LinMap (X k) (Z k) :=
  ⟨fun x => (x,0),fun _ _ => Prod.ext rfl (zero_add _).symm,
    fun c _ => Prod.ext rfl (smul_zero c).symm⟩
def rightL : LinMap (Z k) (Z k) :=
  ⟨fun x => (0,x.2),fun _ _ => Prod.ext (zero_add _).symm rfl,
    fun c _ => Prod.ext (smul_zero c).symm rfl⟩

def ii : ChainMap (small k) (big k) where
  f := both leftL
  fV := linId _
  comm_aug _ := rfl
  comm_d n x := by
    cases n with
    | zero => rfl
    | succ n => exact mz (both leftL (n+1))

def pp : ChainMap (big k) (small k) where
  f := both fstL
  fV := linId _
  comm_aug _ := rfl
  comm_d n x := by
    cases n with
    | zero => rfl
    | succ n => exact mz (both fstL (n+1))

def ht : ∀ n, LinMap ((big k).C n) ((big k).C (n+1))
  | 0 => rightL
  | _+1 => linZero _ _

lemma remL (x : SeqK k × SeqK k) : x + -(x.1, (0 : SeqK k)) = (0,x.2) := by
  ext <;> simp

def retract : ChainSDR (big k) (small k) where
  incl := ii
  proj := pp
  h := ht
  proj_incl n x := by
    match n with
    | 0 | 1 => rfl
    | n+2 => exact trivialLevel (X k) n _ _
  homotopy_zero x := (remL x).trans (Prod.ext (mz sh).symm rfl)
  homotopy_succ n x := by
    cases n with
    | zero => exact (remL x).trans (zero_add _).symm
    | succ n => exact trivialLevel (Z k) n _ _
  h_incl n x := by cases n <;> rfl
  proj_h n x := by
    cases n with
    | zero => rfl
    | succ n => exact trivialLevel (X k) n _ _

def diag : LinMap (Z k) (Z k) where
  fn x := ((1+1+1 : k) • x.1,-x.2)
  map_add _ _ := Prod.ext (smul_add _ _ _) (neg_add _ _)
  map_smul _ _ := Prod.ext (smul_comm _ _ _) (smul_neg _ _).symm

lemma ann (x : (Z k).carrier) :
    (linComp (linPow (linSub diag (linSmul (1+1+1 : k) (linId (Z k)))) 1)
      (linEvalPoly diag [1,1])).fn x = (Z k).zero := by
  revert x
  simp only [linPow,linEvalPoly,linComp,linSub,linId,linSmul,linAdd,linZero,diag,Z,vec,SeqK]
  intro x
  ext <;> simp

lemma scale4 (h2 : (1+1 : k) ≠ 0) : (4 : k) ≠ 0 := by
  convert mul_ne_zero h2 h2 using 1
  ring

lemma projEq (h2 : (1+1 : k) ≠ 0) (x : (Z k).carrier) :
    (linComp (linEvalPoly diag [(4:k)⁻¹]) (linEvalPoly diag [1,1])).fn x =
      (leftL.fn (fstL.fn x)) := by
  have hn := scale4 h2
  revert x
  simp only [linEvalPoly,linComp,linId,linSmul,linAdd,linZero,diag,Z,vec,SeqK,leftL,fstL]
  intro x
  ext <;> simp
  field_simp
  ring

lemma bez (h2 : (1+1 : k) ≠ 0) (x : (Z k).carrier) :
    (linAdd (linComp (linEvalPoly diag [-(4:k)⁻¹])
      (linPow (linSub diag (linSmul (1+1+1 : k) (linId (Z k)))) 1))
      (linComp (linEvalPoly diag [(4:k)⁻¹]) (linEvalPoly diag [1,1]))).fn x = x := by
  change (Z k).add _ ((linComp (linEvalPoly diag [(4:k)⁻¹]) (linEvalPoly diag [1,1])).fn x) = x
  rw [projEq h2]
  have hn := scale4 h2
  revert x
  simp only [linPow,linEvalPoly,linComp,linSub,linId,linSmul,linAdd,linZero,diag,Z,vec,SeqK,leftL,fstL]
  intro x
  ext <;> simp
  field_simp
  ring

def central (h2 : (1+1 : k) ≠ 0) : CentralSplittingData (big k) where
  z := both diag
  chi := 1+1+1
  m := 1
  hm := le_rfl
  q := [1,1]
  a := [-(4:k)⁻¹]
  b := [(4:k)⁻¹]
  comm_aug _ := rfl
  comm_d n x := by
    cases n with
    | zero => exact Prod.ext (sh.map_smul _ x.1).symm rfl
    | succ n => exact mz (both diag (n+1))
  annihil n x := by
    match n with
    | 0 | 1 => exact ann x
    | n+2 => exact trivialLevel (Z k) n _ _
  bezout n x := by
    match n with
    | 0 | 1 => exact bez h2 x
    | n+2 => exact trivialLevel (Z k) n _ _

lemma bigExact : IsExactAug (big k) := by
  apply exactTwo
  · intro v
    obtain ⟨x,hx⟩ := onto v
    exact ⟨(x,0),hx⟩
  · intro x hx
    obtain ⟨y,hy⟩ := ker x.1 hx
    exact ⟨(y,x.2),Prod.ext hy rfl⟩
  · intro x hx
    exact Prod.ext (inject x.1 (congrArg Prod.fst hx)) ((congrArg Prod.snd hx) : (bigD.fn x).2 = (Z k).zero.2)

lemma extraAcyc : IsAcyclic (extra k) := by
  refine ⟨fun x => ⟨x,rfl⟩,?_⟩
  intro n x hx
  refine ⟨(levels (X k) (n+2)).zero,?_⟩
  cases n with
  | zero => exact hx.symm
  | succ n => exact trivialLevel (X k) n _ _

lemma negSeq (v : SeqK k) : (-1:k) • v = -v := neg_one_smul k v

lemma part4 :
    (∀ {k : Type} [Field k], (1 + 1 : k) ≠ 0 →
      ∃ (sl2 : LieAlg k) (V1 : LieMod sl2)
        (M1 Mm1 Mm3 : LieMod sl2)
        (D B A : AugChainComplex k) (S : CentralSplittingData D) (sdr : ChainSDR D B),
        D.V = V1.space ∧ B.V = V1.space ∧
        B.C 0 = M1.space ∧ B.C 1 = Mm3.space ∧
        A.C 0 = Mm1.space ∧ A.C 1 = Mm1.space ∧
        S.chi = 1 + 1 + 1 ∧
        IsExactAug D ∧ IsExactAug B ∧ IsAcyclic A ∧
        (∃ a0 : (A.C 0).carrier, a0 ≠ (A.C 0).zero) ∧
        (∃ b0 : (B.C 0).carrier, B.aug.fn b0 ≠ B.V.zero) ∧
        (∃ b1 : (B.C 1).carrier, (B.d 0).fn b1 ≠ (B.C 0).zero) ∧
        (∀ n x, (sdr.incl.f n).fn ((sdr.proj.f n).fn x) =
          (linComp (linEvalPoly (S.z n) S.b) (linEvalPoly (S.z n) S.q)).fn x) ∧
        -- Genuine Casimir eigenvalues `3`, `-1`, `3` on `M(1)`, `M(-1)`, `M(-3)`
        (∃ e h f : sl2.space.carrier,
          sl2.bracket h e = sl2.space.smul (1 + 1) e ∧
          sl2.bracket h f = sl2.space.neg (sl2.space.smul (1 + 1) f) ∧
          sl2.bracket e f = h ∧
          (∀ v : M1.space.carrier,
            M1.space.add (M1.space.add (M1.act h (M1.act h v))
              (M1.space.smul (1 + 1) (M1.act h v)))
              (M1.space.smul ((1 + 1) * (1 + 1)) (M1.act f (M1.act e v))) =
              M1.space.smul (1 + 1 + 1) v) ∧
          (∀ v : Mm1.space.carrier,
            Mm1.space.add (Mm1.space.add (Mm1.act h (Mm1.act h v))
              (Mm1.space.smul (1 + 1) (Mm1.act h v)))
              (Mm1.space.smul ((1 + 1) * (1 + 1)) (Mm1.act f (Mm1.act e v))) =
              Mm1.space.neg v) ∧
          (∀ v : Mm3.space.carrier,
            Mm3.space.add (Mm3.space.add (Mm3.act h (Mm3.act h v))
              (Mm3.space.smul (1 + 1) (Mm3.act h v)))
              (Mm3.space.smul ((1 + 1) * (1 + 1)) (Mm3.act f (Mm3.act e v))) =
              Mm3.space.smul (1 + 1 + 1) v))) := by
  intro k _ h2
  refine ⟨sl k,standard k,ver 1,ver (-1),ver (-3),big k,small k,extra k,central h2,retract,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,bigExact,exactTwo sh aug _ onto ker inject,extraAcyc,
    ⟨fun _ => 1,?_⟩,⟨fun _ => 1,?_⟩,⟨fun _ => 1,?_⟩,?_,e,h,f,?_,?_,?_,?_,?_,?_⟩
  · intro hx
    exact one_ne_zero (α := k) (congrFun hx 0)
  · intro hx
    exact one_ne_zero (α := k) (congrArg Prod.fst hx)
  · intro hx
    exact one_ne_zero (α := k) (congrFun hx 2)
  · intro n x
    match n with
    | 0 | 1 => exact (projEq h2 x).symm
    | n+2 => exact trivialLevel (Z k) n _ _
  · change br h e = (1+1 : k) • e
    ext <;> simp [br,h,e]; ring
  · change br h f = -((1+1 : k) • f)
    ext <;> simp [br,h,f]; ring
  · change br (e (k := k)) f = h
    ext <;> simp [br,e,f,h]
  · exact cas (1:k) (1+1+1) (by ring)
  · intro v
    exact (cas (-1:k) (-1) (by ring) v).trans (negSeq v)
  · exact cas (-3:k) (1+1+1) (by ring)

end OMA.Aux_mo_487159

open OMA.Aux_mo_487159

theorem OMA.solution : type_of% @OMA.S_mo_487159.main := by
  exact ⟨@part1,@part2,@part3,@part4⟩
