import OMAStatements.S_mo_347375
import Mathlib

-- Problem: mo-347375
-- Upstream: https://mathoverflow.net/questions/347375
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_347375
open OMA.S_mo_347375

instance az (A : AbGrp) : Zero A.carrier := ⟨A.zero⟩
instance aa (A : AbGrp) : Add A.carrier := ⟨A.add⟩
instance an (A : AbGrp) : Neg A.carrier := ⟨A.neg⟩
instance ag (A : AbGrp) : AddCommGroup A.carrier where
  zero := A.zero
  add := A.add
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero x := (A.add_comm _ _).trans (A.zero_add _)
  neg_add_cancel := A.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

def hom {A B : AbGrp} (f : A.carrier → B.carrier)
    (h : ∀ x y, f (A.add x y) = B.add (f x) (f y)) : A.carrier →+ B.carrier :=
  AddMonoidHom.mk' f h

def bd (C : AbCochain) : (i : ℕ) → AddSubgroup (C.obj i).carrier
  | 0 => ⊥
  | i+1 => (hom (C.d i) (C.d_add i)).range

lemma mem (C : AbCochain) (i : ℕ) (x : (C.obj i).carrier) :
    x ∈ bd C i ↔ IsCoboundary C i x := by cases i <;> rfl

lemma exactRel {C : AbCochain} {i : ℕ} {x y : Cocycle C i}
    (h : cohomMk C i x = cohomMk C i y) : CohomRel C i x y := by
  let f : Cohom C i → (C.obj i).carrier ⧸ bd C i :=
    Quot.lift (fun z => QuotientAddGroup.mk z.val)
      (fun a b e => QuotientAddGroup.eq_iff_sub_mem.mpr ((mem C i _).mpr e))
  exact (mem C i _).mp (QuotientAddGroup.eq_iff_sub_mem.mp (show
    QuotientAddGroup.mk x.val = (QuotientAddGroup.mk y.val : (C.obj i).carrier ⧸ bd C i)
    from congrArg f h))

lemma ns {A : Type} [AddCommGroup A] (n : ℕ) (x : A) :
    OMA.S_mo_347375.nsmul 0 (· + ·) n x = n • x := by
  induction n with
  | zero => exact (zero_smul ℕ x).symm
  | succ n ih => rw [OMA.S_mo_347375.nsmul, ih, succ_nsmul]

lemma fs (A : AbGrp) {n : ℕ} (f : Fin n → A.carrier) :
    finSum A f = ∑ j, f j := by
  induction n with
  | zero => exact (Finset.sum_empty).symm
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

variable {m : ℕ} {G : FinGroup m}
def avg (G : FinGroup m) (V : QVec) (f : Fin m → V.carrier) :=
  V.divPos m G.pos (∑ j, f j)

lemma mulAvg (G : FinGroup m) (V : QVec) (f : Fin m → V.carrier) :
    m • avg G V f = ∑ j, f j := by
  rw [← ns]
  exact V.nsmul_divPos m G.pos _

lemma cancel (G : FinGroup m) (V : QVec) {x y : V.carrier}
    (h : m • x = m • y) : x = y := by
  rw [← ns, ← ns] at h
  exact (V.divPos_nsmul m G.pos x).symm.trans
    ((congrArg (V.divPos m G.pos) h).trans (V.divPos_nsmul m G.pos y))

lemma avgMap (G : FinGroup m) (V W : QVec) (p : V.carrier →+ W.carrier)
    (f : Fin m → V.carrier) :
    p (avg G V f) = avg G W (fun j => p (f j)) := by
  apply cancel G W
  rw [← map_nsmul, mulAvg, map_sum, mulAvg]

lemma fixed (G : FinGroup m) (V : QVec) (a : GroupAction G V.toAbGrp)
    (x : V.carrier) (h : IsInvariant G V.toAbGrp a x) : reynolds G V a x = x := by
  unfold reynolds
  rw [fs, show (fun g => a.act g x) = fun _ => x from funext h]
  change avg G V (fun _ => x) = x
  apply cancel G V
  rw [mulAvg, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

lemma inv (G : FinGroup m) (V : QVec) (a : GroupAction G V.toAbGrp)
    (x : V.carrier) : IsInvariant G V.toAbGrp a (reynolds G V a x) := by
  intro g
  let e : Equiv.Perm (Fin m) := ⟨G.mul g, G.mul (G.inv g),
    fun j => by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul],
    fun j => by rw [← G.mul_assoc, G.mul_right_inv, G.one_mul]⟩
  unfold reynolds
  rw [fs]
  let p := hom (a.act g) (a.act_add g)
  change p (avg G V _) = avg G V _
  rw [avgMap]
  apply cancel G V
  rw [mulAvg, mulAvg]
  change ∑ j, a.act g (a.act j x) = _
  simp only [← a.act_mul]
  exact Equiv.sum_comp e (fun j => a.act j x)

variable (C : GQCochain G)
lemma chain (i : ℕ) (x : (C.obj i).carrier) :
    C.d i (reynolds G (C.obj i) (C.action i) x) =
    reynolds G (C.obj (i+1)) (C.action (i+1)) (C.d i x) := by
  unfold reynolds
  rw [fs, fs]
  let p := hom (C.d i) (C.d_add i)
  change p (avg G (C.obj i) _) = avg G (C.obj (i+1)) _
  rw [avgMap]
  exact congrArg (avg G (C.obj (i+1))) (funext fun g => C.d_equiv i g x)

abbrev U (C : GQCochain G) := C.toGAbCochain.toAbCochain
abbrev I (C : GQCochain G) := invCochain C.toGAbCochain

def forget {i : ℕ} (x : Cocycle (I C) i) : Cocycle (U C) i :=
  ⟨x.val.val, congrArg Subtype.val x.property⟩

lemma liftRel {i : ℕ} (x y : Cocycle (I C) i)
    (h : CohomRel (U C) i (forget C x) (forget C y)) :
    cohomMk (I C) i x = cohomMk (I C) i y := by
  apply Quot.sound
  cases i with
  | zero => exact Subtype.ext h
  | succ k =>
    obtain ⟨b,hb⟩ := h
    let z := ((I C).obj (k+1)).add x.val (((I C).obj (k+1)).neg y.val)
    have he : C.d k b = z.val := hb
    refine ⟨⟨reynolds G (C.obj k) (C.action k) b, inv G _ _ _⟩, Subtype.ext ?_⟩
    change C.d k (reynolds G (C.obj k) (C.action k) b) = z.val
    erw [chain, he]
    exact fixed G _ _ _ z.property

lemma avgBd (i : ℕ) (f : Fin m → (C.obj i).carrier)
    (h : ∀ g, IsCoboundary (U C) i (f g)) :
    IsCoboundary (U C) i (avg G (C.obj i) f) := by
  cases i with
  | zero =>
    change ∀ g, f g = 0 at h
    change avg G (C.obj 0) f = 0
    apply cancel G (C.obj 0)
    rw [mulAvg, Finset.sum_eq_zero (fun g _ => h g), smul_zero]
  | succ k =>
    change ∀ g, ∃ b, C.d k b = f g at h
    choose b hb using h
    refine ⟨avg G (C.obj k) b, ?_⟩
    exact (avgMap G _ _ (hom (C.d k) (C.d_add k)) b).trans
      (congrArg (avg G (C.obj (k+1))) (funext hb))

lemma incl (i : ℕ) : IsBijective (inclCohom C.toGAbCochain i) := by
  constructor
  · intro a b
    induction a using Quot.inductionOn with
    | _ x =>
      induction b using Quot.inductionOn with
      | _ y =>
        intro h
        exact liftRel C x y (exactRel (congrArg Subtype.val h))
  · rintro ⟨c,h⟩
    induction c using Quot.inductionOn with
    | _ x =>
      let V := C.obj i
      let a := C.action i
      let u : V.carrier := x.val
      let y : Cocycle (I C) i := ⟨⟨reynolds G V a u, inv G V a u⟩,
        Subtype.ext (by
          change C.d i (reynolds G (C.obj i) (C.action i) u) = (C.obj (i+1)).zero
          have hx : C.d i u = (C.obj (i+1)).zero := x.property
          erw [chain, hx]
          exact fixed G _ _ _ (((I C).obj (i+1)).zero.property))⟩
      refine ⟨cohomMk (I C) i y, Subtype.ext ?_⟩
      change cohomMk (U C) i (forget C y) = cohomMk (U C) i x
      apply Quot.sound
      change IsCoboundary (U C) i (reynolds G V a u - u)
      let f : Fin m → V.carrier := fun g => a.act g u - u
      have he : reynolds G V a u - u = avg G V f := by
        unfold reynolds
        rw [fs]
        change avg G V _ - u = _
        apply cancel G V
        rw [smul_sub, mulAvg, mulAvg]
        simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
      rw [he]
      apply avgBd C i f
      intro g
      let z : Cocycle (U C) i := ⟨a.act g u, by
        change C.d i ((C.action i).act g u) = (C.obj (i+1)).zero
        have hx : C.d i u = (C.obj (i+1)).zero := x.property
        erw [C.d_equiv, hx]
        exact ((I C).obj (i+1)).zero.property g⟩
      exact exactRel (C := U C) (i := i) (x := z) (y := x) (h g)

variable {X E : GQCochain G} {r : ℕ} (T : ThomData G r X E)

def tc (i : ℕ) (x : Cocycle (I X) i) : Cocycle (I E) (r+i) := by
  let u : (X.obj i).carrier := x.val.val
  refine ⟨⟨T.thom i u, fun g => ?_⟩, Subtype.ext ?_⟩
  · change (E.action (r+i)).act g (T.thom i u) = T.thom i u
    rw [← T.thom_equiv, show (X.action i).act g u = u from x.val.property g]
  · change E.d (r+i) (T.thom i u) = (E.obj (r+(i+1))).zero
    rw [← T.thom_d, show X.d i u = (X.obj (i+1)).zero from congrArg Subtype.val x.property]
    exact map_zero (hom (T.thom (i+1)) (T.thom_add (i+1)))

lemma tcRel (i : ℕ) (x y : Cocycle (I X) i) (h : CohomRel (I X) i x y) :
    cohomMk (I E) (r+i) (tc T i x) = cohomMk (I E) (r+i) (tc T i y) := by
  apply liftRel E
  let p := hom (T.thom i) (T.thom_add i)
  let u : (X.obj i).carrier := x.val.val
  let v : (X.obj i).carrier := y.val.val
  change IsCoboundary (U E) (r+i) (p u - p v)
  rw [← map_sub]
  cases i with
  | zero =>
    have he : u - v = 0 := congrArg Subtype.val h
    rw [he, map_zero]
    exact (mem (U E) _ _).mp (bd (U E) _).zero_mem
  | succ k =>
    obtain ⟨b,hb⟩ := h
    have he : X.d k b.val = u - v := congrArg Subtype.val hb
    exact ⟨T.thom k b.val, (T.thom_d k b.val).symm.trans (congrArg p he)⟩

lemma thomBij (i : ℕ) : IsBijective (pushInvCohom T i) := by
  let t : Cohom (I X) i → Cohom (I E) (r+i) :=
    Quot.lift (fun x => cohomMk (I E) (r+i) (tc T i x)) (tcRel T i)
  have left : Function.LeftInverse t (pushInvCohom T i) := by
    intro a
    induction a using Quot.inductionOn with
    | _ x =>
      unfold pushInvCohom
      dsimp only [t, Quot.lift_mk, cohomMk]
      apply liftRel E
      exact T.thom_push_cohom i (forget E x)
  refine ⟨fun _ _ h => left.injective h, ?_⟩
  intro b
  induction b using Quot.inductionOn with
  | _ y =>
    refine ⟨t (cohomMk (I X) i y), ?_⟩
    unfold pushInvCohom
    dsimp only [t, Quot.lift_mk, cohomMk]
    apply liftRel X
    exact T.push_thom_cohom i (forget X y)

def ratV : QVec where
  carrier := ℚ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_left_neg := neg_add_cancel
  divPos n _ x := x / n
  nsmul_divPos n hn x := by
    rw [ns, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
  divPos_nsmul n hn x := by
    rw [ns, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

def pt (V : QVec) (x : V.carrier) : Cocycle (I (pointComplex V)) 0 :=
  ⟨⟨x, fun _ => rfl⟩, Subtype.ext rfl⟩

lemma lineZero (V : QVec) (x : Cocycle (I (unorientedLineComplex V)) 1) :
    x.val.val = V.zero := by
  let u : V.carrier := x.val.val
  have hn : -u = u := x.val.property (1 : Fin 2)
  apply cancel z2Group V
  change (2 : ℕ) • u = (2 : ℕ) • (0 : V.carrier)
  rw [two_smul, smul_zero]
  exact (congrArg (fun z => z + u) hn.symm).trans (neg_add_cancel u)

lemma lineEq (V : QVec) (a b : Cohom (I (unorientedLineComplex V)) 1) : a = b := by
  induction a using Quot.inductionOn with
  | _ x =>
    induction b using Quot.inductionOn with
    | _ y =>
      exact congrArg (cohomMk _ _) (Subtype.ext (Subtype.ext
        ((lineZero V x).trans (lineZero V y).symm)))

def ic (n : ℤ) : Cocycle (invCochain intSwapComplex) 1 :=
  ⟨⟨n, fun _ => rfl⟩, Subtype.ext rfl⟩

lemma bad : ¬ IsInjective (inclCohom intSwapComplex 1) := by
  intro hi
  have eq : cohomMk (invCochain intSwapComplex) 1 (ic 1) =
      cohomMk (invCochain intSwapComplex) 1 (ic 0) := by
    apply hi
    apply Subtype.ext
    apply Quot.sound
    exact ⟨((1 : ℤ), (0 : ℤ)), rfl⟩
  obtain ⟨b,hb⟩ := exactRel eq
  let p : ℤ × ℤ := b.val
  have he : p.2 = p.1 := congrArg Prod.fst (show (p.2,p.1) = p from b.property (1 : Fin 2))
  have hs : p.1 + p.2 = (1 : ℤ) + -0 := congrArg Subtype.val hb
  omega

lemma intEq (a b : CohomInv intSwapComplex 1) : a = b := by
  apply Subtype.ext
  suffices ∀ x y : Cohom intSwapComplex.toAbCochain 1, x = y from this _ _
  intro x y
  induction x using Quot.inductionOn with
  | _ u =>
    induction y using Quot.inductionOn with
    | _ v =>
      apply Quot.sound
      let k : ℤ := (u.val : ℤ) + -(v.val : ℤ)
      exact ⟨(k, (0 : ℤ)), add_zero k⟩

end OMA.Aux_mo_347375

open OMA.S_mo_347375 OMA.Aux_mo_347375

theorem OMA.solution : type_of% @OMA.S_mo_347375.main := by
  refine ⟨?_, ?_, ?_, fun _ _ _ _ T => thomBij T, ⟨ratV, (1 : ℚ), (one_ne_zero : (1 : ℚ) ≠ 0)⟩,
    ?_, bad, ?_⟩
  · intro m G C
    exact ⟨fun i => inv G _ _, fun i => fixed G _ _,
      fun i x => fixed G _ _ _ (inv G _ _ x), chain C, incl C⟩
  · intro G V
    constructor
    · intro f g h
      funext q
      induction q using Quot.inductionOn with
      | _ x => exact congrFun (congrArg Subtype.val h) x
    · intro s
      exact ⟨Quot.lift s.val (fun _ _ h => h.elim fun a => s.property a), Subtype.ext rfl⟩
  · intro H G F V
    constructor
    · intro f g h
      apply Subtype.ext
      funext x
      obtain ⟨y,a⟩ := F.essSurj x
      exact (f.property a).symm.trans
        ((congrFun (congrArg Subtype.val h) y).trans (g.property a))
    · intro s
      refine ⟨⟨fun x => s.val (F.essSurj x).1, ?_⟩, Subtype.ext ?_⟩
      · intro x y a
        exact s.property (F.full (G.comp (F.essSurj x).2
          (G.comp a (G.inv (F.essSurj y).2))))
      · funext y
        exact s.property (F.full (F.essSurj (F.onObj y)).2)
  · rintro V ⟨x,hx⟩ ⟨f,_,sur⟩
    obtain ⟨a,ha⟩ := sur (cohomMk _ _ (pt V x))
    obtain ⟨b,hb⟩ := sur (cohomMk _ _ (pt V V.zero))
    have h := exactRel (ha.symm.trans ((congrArg f (lineEq V a b)).trans hb))
    have he : x - (0 : V.carrier) = 0 := congrArg Subtype.val h
    rw [sub_zero] at he
    exact hx he
  · rintro ⟨f,hi,_⟩
    exact bad (fun x y _ => hi x y (intEq _ _))
