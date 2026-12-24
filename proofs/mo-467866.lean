import OMAStatements.S_mo_467866
import Mathlib

open OMA.S_mo_467866

namespace OMA.P_mo_467866

open Polynomial

instance chZero (X : ChComplex) (n : Int) : Zero (X.C n) := ⟨X.zero n⟩
instance chAdd (X : ChComplex) (n : Int) : Add (X.C n) := ⟨X.add⟩
instance chNeg (X : ChComplex) (n : Int) : Neg (X.C n) := ⟨X.neg⟩

instance chAddCommGroup (X : ChComplex) (n : Int) : AddCommGroup (X.C n) where
  add_assoc := X.add_assoc
  zero_add := X.zero_add
  add_zero x := by
    show X.add x (X.zero n) = x
    rw [X.add_comm]; exact X.zero_add x
  add_comm := X.add_comm
  neg_add_cancel x := by
    show X.add (X.neg x) x = X.zero n
    rw [X.add_comm]; exact X.add_neg x
  nsmul := nsmulRec
  zsmul := zsmulRec

section Gen

variable {X Y Z : ChComplex}

theorem xadd {n : Int} (a b : X.C n) : X.add a b = a + b := rfl
theorem xneg {n : Int} (a : X.C n) : X.neg a = -a := rfl
theorem xzero (n : Int) : X.zero n = (0 : X.C n) := rfl

theorem castCh_heq {a b : Int} (h : a = b) (x : X.C a) : HEq (castCh h x) x := by
  subst h; rfl
theorem castCh_add {a b : Int} (h : a = b) (x y : X.C a) :
    castCh h (x + y) = castCh h x + castCh h y := by subst h; rfl
theorem castCh_add' {a b : Int} (h : a = b) (x y : X.C a) :
    castCh h (X.add x y) = X.add (castCh h x) (castCh h y) := by subst h; rfl
theorem castCh_zero {a b : Int} (h : a = b) : castCh h (0 : X.C a) = 0 := by subst h; rfl
theorem castCh_trans {a b c : Int} (h1 : b = c) (h2 : a = b) (x : X.C a) :
    castCh h1 (castCh h2 x) = castCh (h2.trans h1) x := by subst h1; subst h2; rfl
theorem d_castCh {a b : Int} (h : a = b) (x : X.C a) :
    X.d b (castCh h x) = castCh (congrArg (fun t => t - 1) h) (X.d a x) := by subst h; rfl
theorem map_castCh (f : ChMap X Y) {a b : Int} (h : a = b) (x : X.C a) :
    f.toFun b (castCh h x) = castCh h (f.toFun a x) := by subst h; rfl
theorem map_castCh_heq (f : ChMap X Y) {a b : Int} (h : a = b) (x : X.C a) :
    HEq (f.toFun b (castCh h x)) (f.toFun a x) := by subst h; rfl

theorem d_add' (n : Int) (a b : X.C n) : X.d n (a + b) = X.d n a + X.d n b := X.d_add a b
theorem d_zero (n : Int) : X.d n 0 = 0 := by
  have h := d_add' (X := X) n 0 0
  rw [add_zero] at h
  simpa using h
theorem d_neg (n : Int) (a : X.C n) : X.d n (-a) = -X.d n a := by
  have h := d_add' (X := X) n a (-a)
  rw [add_neg_cancel, d_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem fmap_add (f : ChMap X Y) {n : Int} (a b : X.C n) :
    f.toFun n (a + b) = f.toFun n a + f.toFun n b := f.map_add a b
theorem fmap_zero (f : ChMap X Y) (n : Int) : f.toFun n 0 = 0 := by
  have h := fmap_add f (0 : X.C n) 0
  rw [add_zero] at h
  simpa using h
theorem fmap_neg (f : ChMap X Y) {n : Int} (a : X.C n) : f.toFun n (-a) = -f.toFun n a := by
  have h := fmap_add f a (-a)
  rw [add_neg_cancel, fmap_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem signAct_zero {n : Int} (k : Int) : signAct k (0 : X.C n) = 0 := by
  unfold signAct; split
  · rfl
  · exact neg_zero
theorem signAct_even {n : Int} {k : Int} (h : k % 2 = 0) (x : X.C n) : signAct k x = x := if_pos h

theorem chFinSum_zero' {n : Int} : ∀ (m : Nat) (f : Fin m → X.C n), (∀ i, f i = 0) →
    chFinSum m f = 0
  | 0, _, _ => rfl
  | m + 1, f, h => by
    show X.add _ _ = _
    rw [chFinSum_zero' m _ (fun i => h _), h]
    exact X.zero_add _
theorem chFinSum_zero {n : Int} (m : Nat) : chFinSum m (fun _ => (0 : X.C n)) = 0 :=
  chFinSum_zero' m _ (fun _ => rfl)

theorem isB_iff {n : Int} (x : X.C n) :
    IsBoundary X n x ↔ ∃ y, castCh (Int.add_sub_cancel n 1) (X.d (n + 1) y) = x := Iff.rfl
theorem isB_congr {n : Int} {a b : X.C n} (h : IsBoundary X n a) (e : a = b) :
    IsBoundary X n b := e ▸ h
theorem isB_zero {n : Int} : IsBoundary X n 0 :=
  ⟨0, by
    change castCh (Int.add_sub_cancel n 1) (X.d (n + 1) 0) = 0
    rw [d_zero, castCh_zero]⟩
theorem isB_add {n : Int} {a b : X.C n} (ha : IsBoundary X n a) (hb : IsBoundary X n b) :
    IsBoundary X n (a + b) := by
  obtain ⟨y1, rfl⟩ := ha
  obtain ⟨y2, rfl⟩ := hb
  refine ⟨y1 + y2, ?_⟩
  change castCh _ (X.d (n + 1) (y1 + y2)) = castCh _ _ + castCh _ _
  rw [d_add', castCh_add]
theorem isB_neg {n : Int} {a : X.C n} (ha : IsBoundary X n a) : IsBoundary X n (-a) := by
  obtain ⟨y1, rfl⟩ := ha
  refine ⟨-y1, ?_⟩
  change castCh _ (X.d (n + 1) (-y1)) = -castCh _ _
  rw [d_neg]
  have : ∀ {a b : Int} (h : a = b) (x : X.C a), castCh h (-x) = -castCh h x := by
    intro a b h x; subst h; rfl
  rw [this]
theorem isB_map (f : ChMap X Y) {n : Int} {a : X.C n} (ha : IsBoundary X n a) :
    IsBoundary Y n (f.toFun n a) := by
  obtain ⟨y, rfl⟩ := ha
  refine ⟨f.toFun (n + 1) y, ?_⟩
  change castCh _ (Y.d (n + 1) (f.toFun (n + 1) y)) = f.toFun n (castCh _ (X.d (n + 1) y))
  rw [map_castCh, f.map_d]

theorem cycm (f : ChMap X Y) {n : Int} {x : X.C n} (h : X.d n x = X.zero (n - 1)) :
    Y.d n (f.toFun n x) = Y.zero (n - 1) := by
  rw [← f.map_d, h]; exact fmap_zero f _

theorem qiso_id (X : ChComplex) : IsQuasiIso (chMapId X) := by
  intro n
  refine ⟨fun c hc => hc, fun d => ⟨d, isB_congr isB_zero ?_⟩⟩
  change 0 = d.1 + -d.1
  rw [add_neg_cancel]

theorem qiso_comp (g : ChMap Y Z) (f : ChMap X Y) (hg : IsQuasiIso g) (hf : IsQuasiIso f) :
    IsQuasiIso (chMapComp g f) := by
  intro n
  refine ⟨fun c hc => (hf n).1 c ((hg n).1 ⟨_, cycm f c.2⟩ hc), fun z => ?_⟩
  obtain ⟨b, hb⟩ := (hg n).2 z
  obtain ⟨c, hc⟩ := (hf n).2 b
  refine ⟨c, isB_congr (isB_add (isB_map g hc) hb) ?_⟩
  change g.toFun n (f.toFun n c.1 + -b.1) + (g.toFun n b.1 + -z.1) =
    g.toFun n (f.toFun n c.1) + -z.1
  rw [fmap_add, fmap_neg]; abel

theorem qiso_cancel_left (g : ChMap Y Z) (f : ChMap X Y) (hg : IsQuasiIso g)
    (hgf : IsQuasiIso (chMapComp g f)) : IsQuasiIso f := by
  intro n
  refine ⟨fun c hc => (hgf n).1 c (isB_map g hc), fun b => ?_⟩
  obtain ⟨c, hc⟩ := (hgf n).2 ⟨g.toFun n b.1, cycm g b.2⟩
  refine ⟨c, (hg n).1 ⟨f.toFun n c.1 + -b.1, ?_⟩ (isB_congr hc ?_)⟩
  · change Y.d n (f.toFun n c.1 + -b.1) = 0
    rw [d_add', d_neg]
    have h1 : Y.d n (f.toFun n c.1) = 0 := cycm f c.2
    have h2 : Y.d n b.1 = 0 := b.2
    rw [h1, h2, neg_zero, add_zero]
  · change g.toFun n (f.toFun n c.1) + -g.toFun n b.1 = g.toFun n (f.toFun n c.1 + -b.1)
    rw [fmap_add, fmap_neg]

theorem qiso_cancel_right (g : ChMap Y Z) (f : ChMap X Y) (hf : IsQuasiIso f)
    (hgf : IsQuasiIso (chMapComp g f)) : IsQuasiIso g := by
  intro n
  refine ⟨fun b hb => ?_, fun z => ?_⟩
  · obtain ⟨c, hc⟩ := (hf n).2 b
    have h1 : IsBoundary Z n ((chMapComp g f).toFun n c.1) := by
      refine isB_congr (isB_add (isB_map g hc) hb) ?_
      change g.toFun n (f.toFun n c.1 + -b.1) + g.toFun n b.1 = g.toFun n (f.toFun n c.1)
      rw [fmap_add, fmap_neg]; abel
    have h2 := isB_map f ((hgf n).1 c h1)
    refine isB_congr (isB_add h2 (isB_neg hc)) ?_
    change f.toFun n c.1 + -(f.toFun n c.1 + -b.1) = b.1
    abel
  · obtain ⟨c, hc⟩ := (hgf n).2 z
    exact ⟨⟨f.toFun n c.1, cycm f c.2⟩, hc⟩

theorem qiso_homot (h r : ChMap X Y) (hh : IsQuasiIso h)
    (H : ∀ n (c : Cycle X n), IsBoundary Y n (Y.add (r.toFun n c.1) (Y.neg (h.toFun n c.1)))) :
    IsQuasiIso r := by
  intro n
  refine ⟨fun c hc => (hh n).1 c ?_, fun z => ?_⟩
  · refine isB_congr (isB_add hc (isB_neg (H n c))) ?_
    change r.toFun n c.1 + -(r.toFun n c.1 + -h.toFun n c.1) = h.toFun n c.1
    abel
  · obtain ⟨c, hc⟩ := (hh n).2 z
    refine ⟨c, isB_congr (isB_add (H n c) hc) ?_⟩
    change (r.toFun n c.1 + -h.toFun n c.1) + (h.toFun n c.1 + -z.1) = r.toFun n c.1 + -z.1
    abel

end Gen

/-! Part 2 -/

def mcomp {P : DgOperad} {A B D : DgPAlg P} (g : DgPAlgMor B D) (f : DgPAlgMor A B) :
    DgPAlgMor A D where
  toChMap := chMapComp g.toChMap f.toChMap
  map_act := fun n {p} μ ds xs => by
    show g.toChMap.toFun _ (f.toChMap.toFun _ _) = _
    rw [f.map_act, g.map_act]
    rfl

theorem part2a (P : DgOperad) (adj : BarCobarAdjunction P) :
    ∀ (A B : DgPAlg P) (f : adj.CoalgMor (adj.B A) (adj.B B)),
        IsQuasiIso (adj.linPart f) →
        ∃ (R : DgPAlg P) (l : DgPAlgMor R A) (r : DgPAlgMor R B),
          IsQuasiIso l.toChMap ∧ IsQuasiIso r.toChMap ∧ StrictZigZag P A B := by
  intro A B f hf
  have hr : IsQuasiIso (mcomp (adj.counit B) (adj.Ω_map f)).toChMap :=
    qiso_homot (chMapComp (adj.linPart f) (adj.counit A).toChMap) _
      (qiso_comp _ _ hf (adj.counit_qiso A)) (fun n c => adj.counit_nat_hom f n c)
  exact ⟨_, adj.counit A, mcomp (adj.counit B) (adj.Ω_map f), adj.counit_qiso A, hr,
    StrictZigZag.bwd (adj.counit A) (adj.counit_qiso A)
      (StrictZigZag.fwd _ hr (StrictZigZag.refl B))⟩

theorem part2b (P : DgOperad) (adj : BarCobarAdjunction P) :
    (∀ (A B : DgPAlg P) (f : adj.CoalgMor (adj.B A) (adj.B B)),
          IsQuasiIso (adj.linPart f) →
          ∃ g : adj.CoalgMor (adj.B B) (adj.B A), IsQuasiIso (adj.linPart g)) →
        ∀ (A B : DgPAlg P),
          StrictZigZag P A B ↔
            ∃ f : adj.CoalgMor (adj.B A) (adj.B B), IsQuasiIso (adj.linPart f) := by
  intro hinv A B
  constructor
  · intro hz
    induction hz with
    | refl A => exact ⟨adj.coalgId _, by rw [adj.linPart_id]; exact qiso_id _⟩
    | fwd f hf _ ih =>
      obtain ⟨g, hg⟩ := ih
      exact ⟨adj.coalgComp g (adj.B_map f), by
        rw [adj.linPart_comp, adj.linPart_B_map]; exact qiso_comp _ _ hg hf⟩
    | bwd f hf _ ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨k, hk⟩ := hinv _ _ (adj.B_map f) (by rw [adj.linPart_B_map]; exact hf)
      exact ⟨adj.coalgComp g k, by rw [adj.linPart_comp]; exact qiso_comp _ _ hg hk⟩
  · rintro ⟨f, hf⟩
    obtain ⟨_, _, _, _, _, h⟩ := part2a P adj A B f hf
    exact h

/-! Part 3 -/

abbrev X3 : ChComplex where
  C _ := ZMod 2
  zero _ := 0
  add := fun a b => a + b
  neg := fun a => a
  add_assoc := fun x y z => add_assoc x y z
  zero_add := fun x => zero_add x
  add_comm := fun x y => add_comm x y
  add_neg := fun x => by revert x; decide
  d n x := (n : ZMod 2) * x
  d_add := fun x y => mul_add _ _ _
  d_sq := fun {n} x => by
    show ((n - 1 : Int) : ZMod 2) * ((n : ZMod 2) * x) = 0
    push_cast
    generalize (n : ZMod 2) = a
    revert a x; decide

theorem cast3 {a b : Int} (h : a = b) (x : ZMod 2) : @castCh X3 a b h x = x := by
  subst h; rfl
theorem sign3 {n : Int} (k : Int) (x : ZMod 2) : @signAct X3 n k x = x := by
  unfold signAct; split <;> rfl
theorem chFin3 {n : Int} (m : Nat) : @chFinSum X3 n m (fun _ => (0 : ZMod 2)) = 0 :=
  chFinSum_zero m

abbrev P3 : DgOperad where
  arity _ := X3
  unit := (1 : ZMod 2)
  d_unit := by show ((0 : Int) : ZMod 2) * 1 = 0; simp
  pcomp := fun {m n} _ {p q} μ ν => (μ * ν : ZMod 2)
  pcomp_add_left := fun {m n} _ {p q} μ₁ μ₂ ν => add_mul μ₁ μ₂ ν
  pcomp_add_right := fun {m n} _ {p q} μ ν₁ ν₂ => mul_add μ ν₁ ν₂
  pcomp_leibniz := fun {m n} i {p q} μ ν => by
    simp only [cast3, sign3]
    show ((p + q : Int) : ZMod 2) * (μ * ν) = (p : ZMod 2) * μ * ν + μ * ((q : ZMod 2) * ν)
    push_cast; ring
  pcomp_unit_left := fun ν => heq_of_eq (one_mul _)
  pcomp_unit_right := fun {m} _ {p} μ => heq_of_eq (mul_one _)
  pcomp_seq_assoc := fun {m n r} _ _ {p q s} μ ν ρ => heq_of_eq (mul_assoc _ _ _)
  pcomp_par_assoc := fun {m n r} _ _ _ {p q s} μ ν ρ => by
    apply heq_of_eq
    rw [sign3]
    show μ * ν * ρ = μ * ρ * ν
    ring

def pact : Nat → ZMod 2 → ZMod 2 → ZMod 2
  | 0, μ, x => μ * x
  | _ + 1, _, _ => 0

def A3 : DgPAlg P3 where
  ch := X3
  act := fun n {p} μ _ xs => pact n μ (xs ⟨0, Nat.zero_lt_succ n⟩)
  act_add_op := fun n {p} μ₁ μ₂ ds xs => by
    cases n with
    | zero => exact add_mul _ _ _
    | succ n => show (0 : ZMod 2) = 0 + 0; simp
  act_unit := fun d0 x => heq_of_eq (one_mul _)
  d_act := fun n {p} μ ds xs => by
    cases n with
    | zero =>
      simp only [cast3, sign3, chFinSum, pact]
      simp only [sumDeg]
      simp
      push_cast
      ring
    | succ n =>
      simp only [cast3, sign3, pact]
      simp only [chFin3]
      show ((p + sumDeg ds : Int) : ZMod 2) * 0 = 0 * 0 + 0
      simp

theorem part3 : ∃ (P : DgOperad) (A : DgPAlg P),
      (∃ (n : Nat) (k : Int) (μ : (P.arity n).C k),
        (P.arity n).d k μ ≠ (P.arity n).zero (k - 1)) ∧
      (∃ (k : Int) (x : A.ch.C k), A.ch.d k x ≠ A.ch.zero (k - 1)) :=
  ⟨P3, A3, ⟨0, 1, (1 : ZMod 2), by show ((1 : Int) : ZMod 2) * 1 ≠ 0; decide⟩,
    ⟨1, (1 : ZMod 2), by show ((1 : Int) : ZMod 2) * 1 ≠ 0; decide⟩⟩

/-! Part 4a -/

section P4a

variable {A B : DgAssocAlg}

theorem mulz (B : DgAssocAlg) {p q : Int} (x : B.ch.C p) : B.mul x (0 : B.ch.C q) = 0 := by
  have h := B.mul_add_right x (0 : B.ch.C q) 0
  change B.mul x (0 + 0) = B.mul x 0 + B.mul x 0 at h
  rw [add_zero] at h
  simpa using h
theorem zmul (B : DgAssocAlg) {p q : Int} (y : B.ch.C q) : B.mul (0 : B.ch.C p) y = 0 := by
  have h := B.mul_add_left (0 : B.ch.C p) 0 y
  change B.mul (0 + 0) y = B.mul 0 y + B.mul 0 y at h
  rw [add_zero] at h
  simpa using h
theorem mul_castCh_heq (B : DgAssocAlg) {p p' q q' : Int} (hp : p = p') (hq : q = q')
    (x : B.ch.C p) (y : B.ch.C q) : HEq (B.mul (castCh hp x) (castCh hq y)) (B.mul x y) := by
  subst hp; subst hq; rfl

def liftF (g : DgAssocMor A B) :
    (n : Nat) → (ds : Fin (n + 1) → Int) → (∀ i : Fin (n + 1), A.ch.C (ds i)) →
      B.ch.C (sumDeg ds + (n : Int))
  | 0, ds, xs => castCh (by simp [sumDeg])
      (g.toChMap.toFun (ds ⟨0, Nat.zero_lt_succ 0⟩) (xs ⟨0, Nat.zero_lt_succ 0⟩))
  | _ + 1, _, _ => B.ch.zero _

theorem liftF_succ (g : DgAssocMor A B) (k : Nat) (ds : Fin (k + 1 + 1) → Int)
    (xs : ∀ i : Fin (k + 1 + 1), A.ch.C (ds i)) : liftF g (k + 1) ds xs = 0 := rfl

theorem liftF_zero (g : DgAssocMor A B) (ds : Fin (0 + 1) → Int)
    (xs : ∀ i : Fin (0 + 1), A.ch.C (ds i)) : liftF g 0 ds xs = castCh (by simp [sumDeg])
      (g.toChMap.toFun (ds ⟨0, Nat.zero_lt_succ 0⟩) (xs ⟨0, Nat.zero_lt_succ 0⟩)) := rfl

theorem liftF_pos (g : DgAssocMor A B) (k : Nat) (hk : 0 < k) (ds : Fin (k + 1) → Int)
    (xs : ∀ i : Fin (k + 1), A.ch.C (ds i)) : liftF g k ds xs = 0 := by
  cases k with
  | zero => omega
  | succ k => rfl

def liftAinf (g : DgAssocMor A B) : AInfMor A B where
  f := liftF g
  f_add_0 d0 x y := by
    simp only [liftF]
    rw [g.toChMap.map_add, castCh_add']
  stasheff_zero d0 x := by
    simp only [liftF]
    rw [d_castCh, g.toChMap.map_d, castCh_trans]
  stasheff_succ n ds xs := by
    rcases n with _ | m
    · simp only [chFinSum, Fin.val_mk, liftF_succ]
      simp only [Nat.sub_self, liftF_zero]
      simp only [xzero, xadd, xneg, d_zero, signAct_zero, castCh_zero, neg_zero, add_zero,
        zero_add]
      rw [eq_comm, add_neg_eq_zero]
      rw [signAct_even (by simp [prefixDeg]), signAct_even (by simp)]
      apply eq_of_heq
      refine (castCh_heq _ _).trans ?_
      refine (castCh_heq _ _).trans ?_
      simp only [lt_self_iff_false, dite_false, dite_true]
      refine (map_castCh_heq _ _ _).trans ?_
      refine HEq.trans ?_ (castCh_heq _ _).symm
      refine HEq.trans ?_ (mul_castCh_heq _ _ _ _ _).symm
      exact heq_of_eq (g.map_mul _ _)
    · simp only [liftF_succ]
      simp only [xzero, xadd, xneg, d_zero, signAct_zero, castCh_zero, neg_zero, add_zero,
        zero_add, chFinSum_zero]
      rw [chFinSum_zero' _ _ (fun p => ?_), neg_zero]
      by_cases hp : (p : Nat) = 0
      · rw [liftF_pos g (m + 1 - (p : Nat)) (by omega), mulz, signAct_zero, castCh_zero]
      · rw [liftF_pos g (p : Nat) (by omega), zmul, signAct_zero, castCh_zero]

theorem liftLin (g : DgAssocMor A B) : ainfLinPart (liftAinf g) = g.toChMap := by
  have key : (ainfLinPart (liftAinf g)).toFun = g.toChMap.toFun := by
    funext n x
    show castCh _ (castCh _ (g.toChMap.toFun n x)) = g.toChMap.toFun n x
    rw [castCh_trans]
    rfl
  cases g with
  | mk gc _ =>
    cases gc
    unfold ainfLinPart
    simp only at key
    congr

end P4a

/-! Part 4b -/

abbrev P2 := Polynomial (ZMod 2)
abbrev T := P2 × P2

noncomputable def L : P2 := X - C 1

theorem L_ne : L ≠ 0 := X_sub_C_ne_zero 1

noncomputable def tmul (a b : T) : T := (X * a.1 * b.1, X * (a.1 * b.2 + a.2 * b.1))
noncomputable def td (a : T) : T := (L * a.2, 0)

theorem tmul_zero (a : T) : tmul a 0 = 0 := by simp [tmul]
theorem zero_tmul (a : T) : tmul 0 a = 0 := by simp [tmul]

theorem P2two : (2 : P2) = 0 := by
  have := CharP.cast_eq_zero P2 2
  exact_mod_cast this

theorem T_add_self (x : T) : x + x = 0 := by
  refine Prod.ext ?_ ?_ <;> simp [CharTwo.add_self_eq_zero]

abbrev BX : ChComplex where
  C _ := ZMod 2
  zero _ := 0
  add := fun a b => a + b
  neg := fun a => a
  add_assoc := fun x y z => add_assoc x y z
  zero_add := fun x => zero_add x
  add_comm := fun x y => add_comm x y
  add_neg := fun x => by revert x; decide
  d _ _ := 0
  d_add := fun _ _ => by simp
  d_sq := fun _ => rfl

noncomputable abbrev AX : ChComplex where
  C _ := T
  zero _ := 0
  add := fun a b => a + b
  neg := fun a => a
  add_assoc := fun x y z => add_assoc x y z
  zero_add := fun x => zero_add x
  add_comm := fun x y => add_comm x y
  add_neg := fun x => T_add_self x
  d _ x := td x
  d_add := fun x y => by refine Prod.ext ?_ ?_ <;> simp [td, mul_add]
  d_sq := fun _ => by simp [td]

theorem castB {a b : Int} (h : a = b) (x : ZMod 2) : @castCh BX a b h x = x := by
  subst h; rfl
theorem castA {a b : Int} (h : a = b) (x : T) : @castCh AX a b h x = x := by
  subst h; rfl
theorem signB {n : Int} (k : Int) (x : ZMod 2) : @signAct BX n k x = x := by
  unfold signAct; split <;> rfl
theorem signA {n : Int} (k : Int) (x : T) : @signAct AX n k x = x := by
  unfold signAct; split <;> rfl
theorem chFinA {n : Int} (m : Nat) : @chFinSum AX n m (fun _ => (0 : T)) = 0 :=
  chFinSum_zero m

abbrev BA : DgAssocAlg where
  ch := BX
  mul := fun x y => (x * y : ZMod 2)
  mul_add_left := fun x₁ x₂ y => add_mul x₁ x₂ y
  mul_add_right := fun x y₁ y₂ => mul_add x y₁ y₂
  mul_assoc := fun x y z => heq_of_eq (mul_assoc x y z)
  d_mul := fun {p q} x y => by
    simp only [castB, signB]
    show (0 : ZMod 2) = 0 * y + x * 0
    simp

noncomputable abbrev AA : DgAssocAlg where
  ch := AX
  mul := fun x y => tmul x y
  mul_add_left := fun x₁ x₂ y => by refine Prod.ext ?_ ?_ <;> simp [tmul] <;> ring
  mul_add_right := fun x y₁ y₂ => by refine Prod.ext ?_ ?_ <;> simp [tmul] <;> ring
  mul_assoc := fun x y z => heq_of_eq (by refine Prod.ext ?_ ?_ <;> simp [tmul] <;> ring)
  d_mul := fun {p q} x y => by
    simp only [castA, signA]
    show td (tmul x y) = tmul (td x) y + tmul x (td y)
    refine Prod.ext ?_ ?_
    · simp [td, tmul]; ring
    · simp only [td, tmul, Prod.snd_add, mul_zero, zero_add, add_zero]
      linear_combination (-(X * L * x.2 * y.2)) * P2two

noncomputable def pMor : DgAssocMor AA BA where
  toChMap :=
    { toFun := fun _ a => a.1.eval 1
      map_add := by intro n x y; show (x + y).1.eval 1 = x.1.eval 1 + y.1.eval 1; simp
      map_d := by intro n x; show (L * x.2).eval 1 = 0; simp [L] }
  map_mul := fun x y => by
    show (tmul x y).1.eval 1 = x.1.eval 1 * y.1.eval 1
    simp [tmul]

noncomputable def fB : (n : Nat) → (Fin (n + 1) → ZMod 2) → T
  | 0, xs => (C (xs ⟨0, by omega⟩), 0)
  | 1, xs => (0, C (xs ⟨0, by omega⟩ * xs ⟨1, by omega⟩))
  | _ + 2, _ => 0

theorem fB_succ2 (k : Nat) (xs : Fin (k + 2 + 1) → ZMod 2) : fB (k + 2) xs = 0 := rfl

theorem L_eq : L = X + 1 := by
  unfold L; rw [C_1, sub_eq_add_neg, CharTwo.neg_eq]

theorem fB_ge2 (k : Nat) (hk : 2 ≤ k) (xs : Fin (k + 1) → ZMod 2) : fB k xs = 0 := by
  match k, hk with
  | j + 2, _ => rfl

theorem mulTerm_zero (n : Nat) (hn : 3 ≤ n) (p : Nat) (ys : Fin (p + 1) → ZMod 2)
    (zs : Fin (n - p + 1) → ZMod 2) : tmul (fB p ys) (fB (n - p) zs) = 0 := by
  by_cases hp : p ≤ 1
  · rw [fB_ge2 (n - p) (by omega), tmul_zero]
  · rw [fB_ge2 p (by omega), zero_tmul]

noncomputable def phi : AInfMor BA AA where
  f := fun n _ xs => fB n xs
  f_add_0 d0 x y := by
    show fB 0 (fun _ => x + y) = fB 0 (fun _ => x) + fB 0 (fun _ => y)
    refine Prod.ext ?_ ?_ <;> simp [fB]
  stasheff_zero d0 x := by
    simp only [castA]
    show td (fB 0 (fun _ => x)) = fB 0 (fun _ => 0)
    refine Prod.ext ?_ ?_ <;> simp [td, fB]
  stasheff_succ n ds xs := by
    rcases n with _ | _ | _ | m
    · simp only [castA, signA, castB, chFinSum, fB, Fin.val_mk]
      simp
      refine Prod.ext ?_ ?_
      · simp [td, tmul, L_eq]; ring
      · simp [td, tmul]
    · simp only [castA, signA, castB, chFinSum, fB, Fin.val_mk]
      simp
      refine Prod.ext ?_ ?_
      · simp [td, tmul]
      · simp [td, tmul]
        linear_combination (-(C (xs 0) * C (xs 1) * C (xs 2)) * (1 + X)) * P2two
    · simp only [castA, signA, castB, chFinSum, fB, Fin.val_mk]
      simp
      simp [td, tmul, tmul_zero, zero_tmul]
    · have hn : 3 ≤ m + 1 + 1 + 1 := by omega
      simp only [castA, signA, fB_succ2]
      simp only [mulTerm_zero _ hn, chFinA]
      simp [td]

theorem v_zero {u v : P2} (h : td (u, v) = 0) : v = 0 := by
  have := congrArg Prod.fst h
  simp only [td] at this
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 L_ne
  · exact h1

theorem pq : IsQuasiIso pMor.toChMap := by
  intro n
  constructor
  · rintro ⟨⟨u, v⟩, hc⟩ ⟨y, hy⟩
    have hv : v = 0 := v_zero hc
    have hu : u.eval 1 = 0 := by
      have h2 : @castCh BX _ _ (Int.add_sub_cancel n 1) (BX.d (n + 1) y) =
        pMor.toChMap.toFun n (u, v) := hy
      rw [castB] at h2
      exact h2.symm
    obtain ⟨q, hq⟩ := (dvd_iff_isRoot).mpr hu
    refine ⟨(0, q), ?_⟩
    change @castCh AX _ _ (Int.add_sub_cancel n 1) (td (0, q)) = (u, v)
    rw [castA]
    refine Prod.ext ?_ ?_
    · simp [td, L, hq]
    · simp [td, hv]
  · rintro ⟨b, hb⟩
    refine ⟨⟨(C b, 0), ?_⟩, ⟨0, ?_⟩⟩
    · show td (C b, 0) = 0
      simp [td]
    · change @castCh BX _ _ (Int.add_sub_cancel n 1) (BX.d (n + 1) 0) =
        (C b, (0 : P2)).1.eval 1 + b
      rw [castB]
      simp only [eval_C]
      exact (CharTwo.add_self_eq_zero b).symm

theorem phiq : IsQuasiIso (ainfLinPart phi) := by
  intro n
  constructor
  · rintro ⟨b, hb⟩ ⟨w, hw⟩
    change @castCh AX _ _ _ (td w) = @castCh AX _ _ _ (fB 0 (fun _ => b)) at hw
    have h2 := hw
    rw [castA, castA] at h2
    have h1 := congrArg (fun t => t.1.eval 1) h2
    simp [td, fB, L] at h1
    refine ⟨0, ?_⟩
    change @castCh BX _ _ (Int.add_sub_cancel n 1) (BX.d (n + 1) 0) = b
    rw [castB]
    exact h1
  · rintro ⟨⟨u, v⟩, hc⟩
    have hv : v = 0 := v_zero hc
    refine ⟨⟨u.eval 1, rfl⟩, ?_⟩
    have hr : (C (u.eval 1) + u).IsRoot 1 := by
      simp only [IsRoot, eval_add, eval_C]
      exact CharTwo.add_self_eq_zero _
    obtain ⟨q, hq⟩ := (dvd_iff_isRoot).mpr hr
    refine ⟨(0, q), ?_⟩
    change @castCh AX _ _ _ (td (0, q)) =
      @castCh AX _ _ _ (fB 0 (fun _ => u.eval 1)) + (u, v)
    rw [castA, castA]
    refine Prod.ext ?_ ?_
    · simp only [td, fB, L, Prod.fst_add]
      exact hq.symm
    · simp [td, fB, hv]

theorem nostrict : ∀ g : DgAssocMor BA AA, ¬ IsQuasiIso g.toChMap := by
  intro g hg
  have hm : g.toChMap.toFun 0 1 = tmul (g.toChMap.toFun 0 1) (g.toChMap.toFun 0 1) :=
    g.map_mul (p := 0) (q := 0) (1 : ZMod 2) (1 : ZMod 2)
  have hd : AX.d 0 (g.toChMap.toFun 0 1) = AX.zero (0 - 1) := by
    rw [← g.toChMap.map_d]
    exact fmap_zero g.toChMap _
  rcases hpair : g.toChMap.toFun 0 1 with ⟨u, v⟩
  rw [hpair] at hm hd
  have hv : v = 0 := v_zero hd
  have hu0 : u = X * u * u := congrArg Prod.fst hm
  have hu : u = 0 := by
    have h3 : u * (1 - X * u) = 0 := by linear_combination hu0
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact h4
    · exfalso
      have := congrArg (eval 0) h4
      simp at this
  obtain ⟨y, hy⟩ := (hg 0).1 ⟨(1 : ZMod 2), rfl⟩ ⟨0, by
    change @castCh AX _ _ (Int.add_sub_cancel 0 1) (td 0) = g.toChMap.toFun 0 1
    rw [castA, hpair, hu, hv]
    simp [td]⟩
  change @castCh BX _ _ (Int.add_sub_cancel 0 1) (BX.d (0 + 1) y) = 1 at hy
  rw [castB] at hy
  exact absurd hy (by show ¬ (0 : ZMod 2) = 1; decide)

end OMA.P_mo_467866

open OMA.P_mo_467866

theorem OMA.solution : type_of% @OMA.S_mo_467866.main := by
  refine ⟨⟨qiso_id, fun g f => qiso_comp g f, fun g f => qiso_cancel_left g f,
    fun g f => qiso_cancel_right g f⟩, fun P adj => ⟨part2a P adj, part2b P adj⟩, part3,
    ⟨fun A B g => ⟨liftAinf g, liftLin g⟩, ⟨AA, BA, pMor, phi, pq, phiq, nostrict⟩⟩⟩
