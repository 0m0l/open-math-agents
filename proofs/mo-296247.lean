import OMAStatements.S_mo_296247
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_mo_296247
namespace BarProof

variable {G M N : Type} {p : GroupData G} {m : GModuleData G M}
  {n : GModuleData G N} {R : ResolutionData G}

abbrev ag (h : IsGModule G M p m) : AddCommGroup M where
  add := m.add
  add_assoc := h.add_assoc
  add_comm := h.add_comm
  zero := m.zero
  zero_add := h.zero_add
  add_zero x := by change m.add x m.zero = x; rw [h.add_comm, h.zero_add]
  neg := m.neg
  neg_add_cancel := h.add_left_neg
  nsmul := @nsmulRec M ⟨m.zero⟩ ⟨m.add⟩
  zsmul := @zsmulRec M ⟨m.zero⟩ ⟨m.add⟩ ⟨m.neg⟩ (@nsmulRec M ⟨m.zero⟩ ⟨m.add⟩)

lemma mn (h : IsGModule G M p m) (k : IsGModule G N p n)
    {f : M → N} (a : ∀ x y, f (m.add x y) = n.add (f x) (f y)) (x : M) :
    f (m.neg x) = n.neg (f x) := by
  let := ag h
  let := ag k
  have b : ∀ x y, f (x + y) = f x + f y := a
  have z : f 0 = 0 := by simpa using (b 0 0)
  change f (-x) = -f x
  exact eq_neg_of_add_eq_zero_left (by rw [← b, neg_add_cancel, z])

lemma sq (gp : IsGroup G p) (h : IsGModule G M p m) :
    (∀ x a b, barDelta1 p m (barDelta0 m x) a b = m.zero) ∧
    (∀ f a b c, barDelta2 p m (barDelta1 p m f) a b c = m.zero) ∧
    (∀ f a b c d, barDelta3 p m (barDelta2 p m f) a b c d = m.zero) := by
  let := ag h
  have A : m.add = (· + ·) := rfl
  have B : m.neg = (-·) := rfl
  have C : m.zero = 0 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> intros <;>
    simp only [barDelta3, barDelta2, barDelta1, barDelta0, gSub, h.act_add,
      mn h h (h.act_add _), h.act_mul, gp.mul_assoc] <;>
    simp only [A, B, C] <;> abel

lemma map0 (h : IsGModule G M p m) (k : IsGModule G N p n)
    {f : M → N} (t : IsGHom m n f) (u : M) (a : G) :
    f (barDelta0 m u a) = barDelta0 n (f u) a := by
  simp only [barDelta0, gSub, t.1, t.2, mn h k t.1]

lemma map1 (h : IsGModule G M p m) (k : IsGModule G N p n)
    {f : M → N} (t : IsGHom m n f) (u : G → M) (a b : G) :
    f (barDelta1 p m u a b) = barDelta1 p n (fun x => f (u x)) a b := by
  simp only [barDelta1, gSub, t.1, t.2, mn h k t.1]

lemma map2 (h : IsGModule G M p m) (k : IsGModule G N p n)
    {f : M → N} (t : IsGHom m n f) (u : G → G → M) (a b c : G) :
    f (barDelta2 p m u a b c) = barDelta2 p n (fun x y => f (u x y)) a b c := by
  simp only [barDelta2, gSub, t.1, t.2, mn h k t.1]

lemma map3 (h : IsGModule G M p m) (k : IsGModule G N p n)
    {f : M → N} (t : IsGHom m n f) (u : G → G → G → M) (a b c d : G) :
    f (barDelta3 p m u a b c d) = barDelta3 p n (fun x y z => f (u x y z)) a b c d := by
  simp only [barDelta3, gSub, t.1, t.2, mn h k t.1]

lemma az (h : IsGModule G M p m) {x y : M} (e : m.add x m.zero = y) : x = y := by
  rwa [h.add_comm, h.zero_add] at e

lemma epsSub (r : IsContractedResolution G p R) {x y : R.P0}
    (e : R.eps x = R.eps y) : R.eps (gSub R.m0 x y) = 0 := by
  have z := r.eps_add R.m0.zero R.m0.zero
  have w := r.eps_add (R.m0.neg y) y
  rw [r.isMod0.zero_add] at z
  rw [r.isMod0.add_left_neg] at w
  rw [gSub, r.eps_add, e]
  omega

lemma lift1 (r : IsContractedResolution G p R) (a : G) :
    R.d1 (barPhi1 R a) = barDelta0 R.m0 (barPhi0 R) a := by
  have e := r.h0 (barDelta0 R.m0 (barPhi0 R) a)
  rw [barDelta0, epsSub r (r.eps_act _ _), r.sM1_zero] at e
  exact az r.isMod0 e

lemma lift2 (g : IsGroup G p) (r : IsContractedResolution G p R) (a b : G) :
    R.d2 (barPhi2 p R a b) = barDelta1 p R.m1 (barPhi1 R) a b := by
  have e := r.h1 (barDelta1 p R.m1 (barPhi1 R) a b)
  have z : R.d1 (barDelta1 p R.m1 (barPhi1 R) a b) = R.m0.zero := by
    rw [map1 r.isMod1 r.isMod0 r.d1_hom]
    simp only [lift1 r]
    exact (sq g r.isMod0).1 _ a b
  rw [z, r.s0_zero] at e
  exact az r.isMod1 e

lemma lift3 (g : IsGroup G p) (r : IsContractedResolution G p R) (a b c : G) :
    R.d3 (barPhi3 p R a b c) = barDelta2 p R.m2 (barPhi2 p R) a b c := by
  have e := r.h2 (barDelta2 p R.m2 (barPhi2 p R) a b c)
  have z : R.d2 (barDelta2 p R.m2 (barPhi2 p R) a b c) = R.m1.zero := by
    rw [map2 r.isMod2 r.isMod1 r.d2_hom]
    simp only [lift2 g r]
    exact (sq g r.isMod1).2.1 _ a b c
  rw [z, r.s1_zero] at e
  exact az r.isMod2 e

lemma lift4 (g : IsGroup G p) (r : IsContractedResolution G p R) (a b c d : G) :
    R.d4 (R.s3 (barDelta3 p R.m3 (barPhi3 p R) a b c d)) = barDelta3 p R.m3 (barPhi3 p R) a b c d := by
  have e := r.h3 (barDelta3 p R.m3 (barPhi3 p R) a b c d)
  have z : R.d3 (barDelta3 p R.m3 (barPhi3 p R) a b c d) = R.m2.zero := by
    rw [map3 r.isMod3 r.isMod2 r.d3_hom]
    simp only [lift3 g r]
    exact (sq g r.isMod2).2.2 _ a b c d
  rw [z, r.s2_zero] at e
  exact az r.isMod3 e

lemma diff (h : IsGModule G M p m) (k : IsGModule G N p n)
    {f : M → N} (t : IsGHom m n f) (x y : M) :
    f (gSub m x y) = gSub n (f x) (f y) := by
  rw [gSub, t.1, mn h k t.1, gSub]

lemma sub0 (h : IsGModule G M p m) (x y : M) (a : G) :
    barDelta0 m (gSub m x y) a = gSub m (barDelta0 m x a) (barDelta0 m y a) := by
  let := ag h
  have A : m.add = (· + ·) := rfl
  have B : m.neg = (-·) := rfl
  simp only [barDelta0, gSub, h.act_add, mn h h (h.act_add _)]
  simp only [A, B]
  abel

lemma sub1 (h : IsGModule G M p m) (x y : G → M) (a b : G) :
    barDelta1 p m (fun u => gSub m (x u) (y u)) a b =
    gSub m (barDelta1 p m x a b) (barDelta1 p m y a b) := by
  let := ag h
  have A : m.add = (· + ·) := rfl
  have B : m.neg = (-·) := rfl
  simp only [barDelta1, gSub, h.act_add, mn h h (h.act_add _)]
  simp only [A, B]
  abel

lemma cancel (h : IsGModule G M p m) {x y : M} (e : gSub m x y = m.zero) : x = y := by
  let := ag h
  exact sub_eq_zero.mp (show x - y = 0 from e)

section

lemma es (f : G → ℤ) (w : List (G × ℤ)) (s : ℤ) :
    w.foldl (fun a b => a + b.2 * f b.1) s = s + evalList f w := by
  induction w generalizing s with
  | nil => simp [evalList]
  | cons a l ih =>
    simp only [evalList, List.foldl_cons]
    rw [ih, ih (0 + _)]
    omega

lemma ec (f : G → ℤ) (a : G × ℤ) (l : List (G × ℤ)) :
    evalList f (a :: l) = a.2 * f a.1 + evalList f l := by
  simp only [evalList, List.foldl_cons, zero_add]
  exact es _ _ _

lemma ee (f : G → ℤ) : evalList f [] = 0 := rfl

lemma ea (f : G → ℤ) (l w : List (G × ℤ)) :
    evalList f (l ++ w) = evalList f l + evalList f w := by
  unfold evalList
  rw [List.foldl_append, es f w]; rfl

variable [DecidableEq G] [DecidableEq M]

lemma extZ {u v : ZG G} (h : ∀ f, zgEval f u = zgEval f v) : u = v := by
  induction u using Quot.ind with | _ u =>
  induction v using Quot.ind with | _ v =>
  apply Quot.sound
  intro x
  have E (l : List (G × ℤ)) :
      coeffList l x = evalList (fun y => if y = x then 1 else 0) l := by
    unfold coeffList evalList
    congr 1
    funext a b
    by_cases h : b.1 = x <;> simp [h]
  rw [E, E]
  exact h (fun y => if y = x then 1 else 0)

lemma ez (f : G → ℤ) : zgEval f zgZero = 0 := rfl

lemma addE (f : G → ℤ) (u v : ZG G) :
    zgEval f (zgAdd u v) = zgEval f u + zgEval f v := by
  induction u using Quot.ind with | _ u =>
  induction v using Quot.ind with | _ v =>
  exact ea f u v

lemma lin (f : M → ℤ) (F : G → List (M × ℤ)) (u : ZG G) :
    zgEval f (zgLinExt F u) = zgEval (fun g => evalList f (F g)) u := by
  induction u using Quot.ind with | _ u =>
  change evalList f (linExtList F u) = evalList (fun g => evalList f (F g)) u
  induction u with
  | nil => rfl
  | cons a l ih =>
    have sc (w : List (M × ℤ)) :
        evalList f (w.map (fun q => (q.1, a.2 * q.2))) = a.2 * evalList f w := by
      induction w with
      | nil => simp [ee]
      | cons q w i => simp only [List.map_cons, ec, i]; ring
    unfold linExtList at *
    rw [List.flatMap_cons, ea, sc, ih, ec]

lemma plusE (f g : G → ℤ) (u : ZG G) :
    zgEval (fun x => f x + g x) u = zgEval f u + zgEval g u := by
  induction u using Quot.ind with | _ u =>
  change evalList (fun x => f x + g x) u = evalList f u + evalList g u
  induction u with
  | nil => rfl
  | cons a l ih => simp only [ec, ih]; ring

lemma scaleE (c : ℤ) (f : G → ℤ) (u : ZG G) :
    zgEval (fun x => c * f x) u = c * zgEval f u := by
  induction u using Quot.ind with | _ u =>
  change evalList (fun x => c * f x) u = c * evalList f u
  induction u with
  | nil => simp [ee]
  | cons a l ih => simp only [ec, ih]; ring

lemma zeroE (u : ZG G) : zgEval (fun _ => 0) u = 0 := by
  simpa using scaleE 0 (fun _ => 0) u

lemma negE (f : G → ℤ) (u : ZG G) : zgEval f (zgNeg u) = - zgEval f u := by
  rw [zgNeg, lin]
  simpa [ec, ee] using scaleE (-1) f u

lemma actE (f : G → ℤ) (p : GroupData G) (a : G) (u : ZG G) :
    zgEval f (zgAct p a u) = zgEval (fun x => f (p.mul a x)) u := by
  simp [zgAct, lin, ec, ee]

lemma zm (g : IsGroup G p) : IsGModule G (ZG G) p (zgModuleData p) := by
  constructor <;> intros <;> apply extZ <;> intro f <;>
    simp [zgModuleData, addE, actE, ez, negE, add_assoc, add_comm, g.mul_assoc, g.one_mul]

lemma point (f : G → ℤ) (x : G) (a : ℤ) :
    zgEval f (Quot.mk (@zgEqv G _) [(x,a)]) = a * f x := by
  change evalList f [(x,a)] = _
  rw [ec, ee, add_zero]

end

lemma sg (x y : ℤ) : intSgn (x+y) = intSgn x * intSgn y := by
  unfold intSgn
  split_ifs <;> omega

lemma signMod (f : G → ℤ) (e : f p.one = 1)
    (w : ∀ a b, f (p.mul a b) = f a * f b) :
    IsGModule G ℤ p ⟨0, Int.add, Int.neg, fun g x => f g * x⟩ :=
  ⟨add_assoc, add_comm, zero_add, neg_add_cancel, fun x => by change f p.one * x = x; rw [e, one_mul],
   fun a b x => by change f (p.mul a b) * x = _; rw [w, mul_assoc],
   fun a x y => mul_add (f a) x y⟩

lemma signHom [DecidableEq G] (f : G → ℤ)
    (w : ∀ a b, f (p.mul a b) = f a * f b) :
    IsGHom (zgModuleData p) (⟨0, Int.add, Int.neg, fun g x => f g * x⟩ : GModuleData G ℤ)
      (zgEval f) :=
  ⟨addE f, fun a u => by
    change zgEval f (zgAct p a u) = f a * zgEval f u
    simp only [actE, w, scaleE]⟩

lemma pgG : IsGroup Pg pgGroup := by
  constructor
  · intro a b c
    simp only [pgGroup, sg, Prod.mk.injEq]
    constructor <;> ring
  · intro a; simp [pgGroup]
  · intro a; simp [pgGroup, show intSgn 0 = 1 from rfl]
  · intro a
    simp only [pgGroup, intSgn]
    split <;> simp

lemma pgM : IsGModule Pg ℤ pgGroup pgSgnMod :=
  signMod (fun a : Pg => intSgn a.1) rfl (fun a b => sg a.1 b.1)

lemma pgH : IsGHom pgResData.m2 pgSgnMod pgOrientCocycle :=
  signHom (p := pgGroup) (fun a => intSgn a.1) (fun a b => sg a.1 b.1)

lemma prodM (h : IsGModule G M p m) :
    IsGModule G (M × M) p (prodModuleData m m) := by
  have q (x : M) : m.add x (m.neg x) = m.zero := by rw [h.add_comm, h.add_left_neg]
  constructor <;> intros <;> simp [q, prodModuleData, h.add_assoc, h.add_comm,
    h.zero_add, h.act_one, h.act_mul, h.act_add]

lemma unitM : IsGModule G Unit p (unitModuleData G) := by
  constructor <;> intros <;> rfl

lemma path (F : ℤ → G) (f : G → ℤ) (H : ℤ → ℤ)
    (e : ∀ i, f (F i) = H (i+1) - H i) (x : ℤ) :
    evalList f (match x with
      | .ofNat n => (List.range n).map (fun i => (F (.ofNat i), 1))
      | .negSucc n => (List.range (n+1)).map (fun i => (F (.negSucc i), -1))) =
      H x - H 0 := by
  cases x with
  | ofNat n =>
    induction n with
    | zero => simp [ee]
    | succ n ih =>
      simp only [List.range_succ, List.map_append, List.map_singleton, ea, ec,
        ee, e, one_mul, ih, Int.ofNat_eq_natCast, Nat.cast_succ] at *
      omega
  | negSucc n =>
    induction n with
    | zero => simp [ec, ee, e]
    | succ n ih =>
      dsimp only at ih ⊢
      rw [@List.range_succ (n+1), List.map_append, ea, ih]
      simp only [List.map_singleton, ec, ee, e, show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      ring

lemma Bstep (f : Pg → ℤ) (x y : ℤ) :
    evalList f (pgRangeB x (y+1)) = evalList f (pgRangeB x y) + f (x,y) := by
  cases y with
  | ofNat n =>
    change evalList f (pgRangeB x (.ofNat (n+1))) = _
    simp [pgRangeB, List.range_succ, ea, ec, ee]
  | negSucc n =>
    cases n with
    | zero =>
      rw [show Int.negSucc 0 + 1 = 0 by rfl]
      simp [pgRangeB, ec, ee]
    | succ n =>
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      simp only [pgRangeB, @List.range_succ (n+1), List.map_append, ea,
        List.map_singleton, ec, ee]
      ring

lemma alongA (f : Pg → ℤ) (H : ℤ → ℤ) (e : ∀ i, f (i,0) = H (i+1) - H i) (x : ℤ) :
    evalList f (pgRangeA x) = H x - H 0 := by
  have l := path (fun i => (i,0)) f H e x
  cases x <;> exact l

lemma alongB (f : Pg → ℤ) (x : ℤ) (H : ℤ → ℤ)
    (e : ∀ i, f (x,i) = H (i+1) - H i) (y : ℤ) :
    evalList f (pgRangeB x y) = H y - H 0 := by
  have l := path (fun i => (x,i)) f H e y
  cases y <;> exact l

lemma Ap (f : Pg → ℤ) (x : ℤ) :
    evalList f (pgRangeA (x+1)) = evalList f (pgRangeA x) + f (x,0) := by
  cases x with
  | ofNat n =>
    change evalList f (pgRangeA (.ofNat (n+1))) = _
    simp [pgRangeA, List.range_succ, ea, ec, ee]
  | negSucc n =>
    cases n with
    | zero =>
      rw [show Int.negSucc 0 + 1 = 0 by rfl]
      simp [pgRangeA, ec, ee]
    | succ n =>
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      simp only [pgRangeA, @List.range_succ (n+1), List.map_append, ea,
        List.map_singleton, ec, ee]
      ring

lemma B0 (f : Pg → ℤ) (x : ℤ) : evalList f (pgRangeB x 0) = 0 := rfl
lemma A0 (f : Pg → ℤ) : evalList f (pgRangeA 0) = 0 := rfl

lemma reflB (f : Pg → ℤ) (x y : ℤ) :
    evalList (fun g : Pg => f (g.1+1,-g.2 + -1) + f g) (pgRangeB x y) =
      evalList f (pgRangeB x y) - evalList f (pgRangeB (x+1) (-y)) := by
  let H := fun i => evalList f (pgRangeB x i) - evalList f (pgRangeB (x+1) (-i))
  rw [alongB _ x H]
  · simp [H, B0]
  · intro i
    dsimp [H]
    rw [Bstep f x, show -(i+1) = -i + -1 by ring]
    have t := Bstep f (x+1) (-i + -1)
    rw [show -i + -1 + 1 = -i by ring] at t
    omega

lemma db (f : Pg → ℤ) (x y : ℤ) :
    evalList (fun g : Pg => f (g.1,g.2+1) + -f g) (pgRangeB x y) =
      f (x,y) - f (x,0) := alongB _ x (fun i => f (x,i)) (fun _ => rfl) _

lemma da (f : Pg → ℤ) (x : ℤ) :
    evalList (fun g : Pg => f (g.1+1,-g.2) + -f g) (pgRangeA x) =
      f (x,0) - f (0,0) := alongA _ (fun i => f (i,0)) (fun i => by simp [sub_eq_add_neg]) _

set_option maxHeartbeats 2000000 in
lemma pgR : IsContractedResolution Pg pgGroup pgResData := by
  refine ⟨zm pgG, prodM (zm pgG), zm pgG, unitM, unitM, addE _, ?_,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    ?_, ?_, ?_, fun _ => rfl, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  all_goals simp only [pgResData, prodModuleData, zgModuleData]
  all_goals intros
  all_goals try apply Prod.ext
  all_goals try apply extZ; intro f
  all_goals try simp only [addE, actE,
    lin, point, ec, ee, ez, pgG.mul_assoc, one_mul, neg_one_mul, add_zero,
    zero_add, add_neg_cancel, zeroE, mul_one, zero_mul]
  · ring
  all_goals simp only [pgGroup, show intSgn 0 = 1 by rfl, show intSgn 1 = -1 by rfl,
    one_mul, neg_one_mul, add_zero, Bstep, Ap, reflB, add_neg_cancel, zeroE,
    db, neg_add_cancel, zero_add, show ∀ a b : ℤ, a + b + -a = b by intros; ring]
  · rename_i u
    rw [← plusE, ← zeroE u]
    congr 1; funext a; ring
  · erw [addE, point, mul_comm, ← scaleE]
    simp only [addE, lin, ec, ee, one_mul, neg_one_mul, add_zero, da, db, ← plusE]
    congr 1; funext a; ring
  · rw [← plusE]
    congr 1; funext a; ring
  · rw [← add_assoc, ← plusE]
    simp [zeroE, show ∀ a b : ℤ, a - b + (b + -a) = 0 by intros; ring]

lemma pg1 (a : Pg) (f : Pg → ℤ) :
    zgEval f (barPhi1 pgResData a).1 = evalList f (pgRangeA a.1) := by
  simp only [barPhi1, barPhi0, gSub, pgResData, zgModuleData]
  erw [lin, addE, actE, negE, point, point]
  simp [A0, pgGroup,
    show intSgn 0 = 1 from rfl]

lemma pgX (a b : Pg) : extractBar2 pgGroup pgResData pgOrientCocycle a b =
    intSgn a.1 * a.2 * b.1 := by
  let f := fun g : Pg => intSgn g.1
  let B := fun g : Pg => evalList f (pgRangeB g.1 g.2)
  change zgEval f (zgLinExt (fun g : Pg => pgRangeB g.1 g.2)
    (zgAdd (zgAdd (zgAct pgGroup a (barPhi1 pgResData b).1)
      (zgNeg (barPhi1 pgResData (pgGroup.mul a b)).1)) (barPhi1 pgResData a).1)) = _
  erw [lin, addE, addE, actE, negE, pg1, pg1, pg1]
  have E (x y : ℤ) : evalList f (pgRangeB x y) = intSgn x * y := by
    rw [alongB f x (fun i => intSgn x * i)]
    · ring
    · intro i; dsimp [f]; ring
  have Z (x : ℤ) : evalList B (pgRangeA x) = 0 := by
    rw [alongA B (fun _ => 0) (by intro i; simp [B, B0])]
    rfl
  change evalList (fun x => B (pgGroup.mul a x)) _ + -evalList B _ + evalList B _ = _
  rw [Z, Z, alongA _ (fun i => intSgn a.1 * a.2 * i)]
  · ring
  · intro i
    simp only [B, pgGroup, E, sg]
    unfold intSgn
    split_ifs <;> ring

section
variable {k : ℕ} (h : 1 ≤ k)

def C (i : ℕ) : CycEven k := ⟨i % (2*k), Nat.mod_lt _ (by omega)⟩

lemma cv (i : ℕ) (e : i < 2*k) : (C h i).val = i := Nat.mod_eq_of_lt e
lemma co : C h 0 = (cycGroup k h).one := Fin.ext (Nat.zero_mod _)
lemma cn : C h (2*k) = (cycGroup k h).one := Fin.ext (Nat.mod_self _)
lemma repC (a : CycEven k) : C h a.val = a := Fin.ext (cv h _ a.isLt)
lemma cm (i j : ℕ) : (cycGroup k h).mul (C h i) (C h j) = C h (i+j) :=
  Fin.ext (Nat.add_mod _ _ _).symm

lemma cg : IsGroup (CycEven k) (cycGroup k h) := by
  constructor
  · intro a b c; apply Fin.ext
    simp [cycGroup, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  · intro a; apply Fin.ext; simp [cycGroup, Nat.mod_eq_of_lt a.isLt]
  · intro a; apply Fin.ext; simp [cycGroup, Nat.mod_eq_of_lt a.isLt]
  · intro a; apply Fin.ext
    simp only [cycGroup, Nat.mod_add_mod, Nat.sub_add_cancel a.isLt.le, Nat.mod_self]

def S (a : CycEven k) : ℤ := intSgn a.val

lemma remC (a b : CycEven k) :
    ((cycGroup k h).mul a b).val =
      if 2*k ≤ a.val + b.val then a.val + b.val - 2*k else a.val + b.val := by
  change (_ + _) % _ = _
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

lemma sm (a b : CycEven k) : S ((cycGroup k h).mul a b) = S a * S b := by
  unfold S
  rw [← sg, remC]
  unfold intSgn
  split_ifs <;> omega

lemma cM : IsGModule (CycEven k) ℤ (cycGroup k h) (cycSgnMod k) :=
  signMod S rfl (sm h)

lemma cH : IsGHom (cycResData k h).m1 (cycSgnMod k) (cycSgnCocycle k) :=
  signHom S (sm h)

def P (f : CycEven k → ℤ) (i : ℕ) := evalList f (cycPrefix k h i)
lemma P0 (f : CycEven k → ℤ) : P h f 0 = 0 := rfl
lemma Ps (f : CycEven k → ℤ) (i : ℕ) : P h f (i+1) = P h f i + f (C h i) := by
  simp [P, cycPrefix, List.range_succ, ea, ec, ee, C]

lemma transP (f : CycEven k → ℤ) (a : CycEven k) (i : ℕ) :
    P h (fun x => f ((cycGroup k h).mul a x)) i + P h f a.val =
      P h f (a.val+i) := by
  induction i with
  | zero => simp [P0]
  | succ i ih =>
    rw [Ps, ← Nat.add_assoc, Ps h f (a.val+i), ← cm, repC]
    omega

lemma periodic (f : CycEven k → ℤ) (i : ℕ) :
    P h f (2*k+i) = P h f (2*k) + P h f i := by
  induction i with
  | zero => simp [P0]
  | succ i ih =>
    rw [← Nat.add_assoc, Ps, ih, Ps h f i, ← cm, cn, (cg h).one_mul, add_assoc]

lemma invP (f : CycEven k → ℤ) (a : CycEven k) :
    P h (fun x => f ((cycGroup k h).mul a x)) (2*k) = P h f (2*k) := by
  have t := transP h f a (2*k)
  rw [Nat.add_comm a.val, periodic] at t
  omega

def D (f : CycEven k → ℤ) (a : CycEven k) :=
  f ((cycGroup k h).mul a (C h 1)) + -f a

def T (f : CycEven k → ℤ) (a : CycEven k) :=
  if a.val = 2*k-1 then f (cycGroup k h).one else 0

def Q (f : CycEven k → ℤ) (a : CycEven k) := P h f a.val

lemma PD (f : CycEven k → ℤ) (i : ℕ) :
    P h (D h f) i = f (C h i) - f (cycGroup k h).one := by
  induction i with
  | zero => simp [P0, co]
  | succ i ih => rw [Ps, ih, D, cm]; ring

lemma PT (f : CycEven k → ℤ) (i : ℕ) (l : i < 2*k) : P h (T h f) i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Ps, ih (by omega), T, cv h i (by omega), if_neg (by omega), add_zero]

lemma PTn (f : CycEven k → ℤ) : P h (T h f) (2*k) = f (cycGroup k h).one := by
  let i := 2*k-1
  have e : 2*k = i+1 := by unfold i; omega
  conv => lhs; arg 3; rw [e]
  rw [Ps, PT h _ i (by omega), T, cv h i (by omega), if_pos rfl, zero_add]

lemma DQ (f : CycEven k → ℤ) (a : CycEven k) :
    T h (fun _ => P h f (2*k)) a + D h (Q h f) a = f a := by
  have t := Ps h f a.val
  rw [repC] at t
  unfold T D Q
  rw [remC, cv h 1 (by omega)]
  split_ifs with e b
  · rw [show a.val + 1 - 2*k = 0 by omega, P0]
    rw [show a.val+1 = 2*k by omega] at t
    dsimp only
    omega
  · omega
  · omega
  · omega

lemma sumSign (i : ℕ) (e : i ≤ 2*k) : P h S i = ((i%2 : ℕ) : ℤ) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Ps, ih (by omega), S, cv h i (by omega)]
    unfold intSgn; split <;> omega

lemma normE (f : CycEven k → ℤ) (a : CycEven k) :
    evalList f ((List.range (2*k)).map (fun j =>
      ((cycGroup k h).mul a (C h j), 1))) = P h f (2*k) := by
  rw [← invP h f a]
  unfold P cycPrefix
  generalize List.range (2*k) = l
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, ec, ih]; rfl

lemma topE (f : CycEven k → ℤ) (a : CycEven k) :
    evalList f (if a.val = 2*k-1 then [((cycGroup k h).one,1)] else []) = T h f a := by
  unfold T; split <;> simp [ec, ee]

lemma cD (f : CycEven k → ℤ) (u : ZG (CycEven k)) :
    zgEval f ((cycResData k h).d1 u) = zgEval (D h f) u := by
  simp [cycResData, lin, ec, ee]; rfl

lemma cN (f : CycEven k → ℤ) (u : ZG (CycEven k)) :
    zgEval f ((cycResData k h).d2 u) = zgEval (fun _ => P h f (2*k)) u := by
  unfold cycResData
  rw [lin]
  exact congrArg (fun F => zgEval F u) (funext (normE h f))

lemma cQ (f : CycEven k → ℤ) (u : ZG (CycEven k)) :
    zgEval f ((cycResData k h).s0 u) = zgEval (Q h f) u :=
  lin _ (fun a : CycEven k => cycPrefix k h a.val) _

lemma cT (f : CycEven k → ℤ) (u : ZG (CycEven k)) :
    zgEval f ((cycResData k h).s1 u) = zgEval (T h f) u := by
  unfold cycResData
  rw [lin]
  exact congrArg (fun F => zgEval F u) (funext (topE h f))

lemma hzero (u : ZG (CycEven k)) (f : CycEven k → ℤ) :
    zgEval f ((cycResData k h).d1 ((cycResData k h).s0 u)) +
      zgEval (fun _ => 1) u * f (cycGroup k h).one = zgEval f u := by
  erw [cD, cQ, mul_comm (zgEval _ u), ← scaleE, ← plusE]
  congr 1; funext a
  simp [Q, PD, repC]

lemma hone (u : ZG (CycEven k)) (f : CycEven k → ℤ) :
    zgEval f ((cycResData k h).d2 ((cycResData k h).s1 u)) +
      zgEval f ((cycResData k h).s0 ((cycResData k h).d1 u)) = zgEval f u := by
  erw [cN, cT, cQ, cD, ← plusE]
  exact congrArg (fun F => zgEval F u) (funext (DQ h f))

set_option maxHeartbeats 2000000 in
lemma cR : IsContractedResolution (CycEven k) (cycGroup k h) (cycResData k h) := by
  have z := zm (cg h)
  have d : IsGHom (cycResData k h).m1 (cycResData k h).m0 (cycResData k h).d1 := by
    constructor
    · intro u v; apply extZ; intro f
      erw [cD, addE, addE, cD, cD]
    · intro a u; apply extZ; intro f
      erw [cD, actE, actE, cD]
      congr 1; funext b; simp [D, (cg h).mul_assoc]
  have n : IsGHom (cycResData k h).m2 (cycResData k h).m1 (cycResData k h).d2 := by
    constructor
    · intro u v; apply extZ; intro f
      erw [cN, addE, addE, cN, cN]
    · intro a u; apply extZ; intro f
      erw [cN, actE, actE, cN, invP]
  have dn (u : ZG (CycEven k)) :
      (cycResData k h).d1 ((cycResData k h).d2 u) = zgZero := by
    apply extZ; intro f
    erw [cD, cN, PD, cn, sub_self, zeroE, ez]
  refine ⟨z,z,z,z,z,addE _,fun a u => actE (fun _ => 1) _ a u,d,n,d,n,?_,
    dn,?_,dn,?_,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · intro u
    change zgEval (fun _ => 1) ((cycResData k h).d1 u) = 0
    erw [cD h (fun _ => 1), show D h (fun _ => 1) = fun _ => 0 from rfl, zeroE]
  · intro u; apply extZ; intro f
    erw [cN, cD, show D h (fun _ => P h f (2*k)) = fun _ => 0 by
      funext a; simp [D], zeroE, ez]
  · apply extZ; intro f; erw [point, zero_mul, ez]
  · intro i; exact (point (fun _ => 1) (cycGroup k h).one i).trans (mul_one i)
  · intro u; apply extZ; intro f
    erw [addE, point]
    exact hzero h u f
  · intro u; apply extZ; intro f; erw [addE]; exact hone h u f
  · intro u; apply extZ; intro f
    erw [addE, cD, cQ, cT, cN, PTn, ← plusE]
    congr 1; funext a; simp [Q, PD, repC]
  · intro u; apply extZ; intro f; erw [addE]; exact hone h u f

def carry (a b : CycEven k) : ℤ := if 2*k ≤ a.val+b.val then 1 else 0

lemma ph1 (f : CycEven k → ℤ) (a : CycEven k) :
    zgEval f (barPhi1 (cycResData k h) a) = P h f a.val := by
  unfold barPhi1 barPhi0 gSub
  erw [cQ]
  let e : ZG (CycEven k) := (cycResData k h).sM1 1
  change zgEval (Q h f) (zgAdd (zgAct (cycGroup k h) a e) (zgNeg e)) = _
  erw [addE, actE, negE, point, point]
  rw [(cg h).mul_one]
  change 1 * P h f a.val + -(1 * 0) = _
  ring

lemma ph2 (f : CycEven k → ℤ) (a b : CycEven k) :
    zgEval f (barPhi2 (cycGroup k h) (cycResData k h) a b) =
      f (cycGroup k h).one * carry a b := by
  unfold barPhi2 gSub
  erw [cT]
  let p := cycGroup k h
  let L : CycEven k → ZG (CycEven k) := barPhi1 (cycResData k h)
  change zgEval (T h f) (zgAdd (zgAdd (zgAct p a (L b)) (zgNeg (L (p.mul a b)))) (L a)) = _
  unfold L p
  erw [addE, addE, actE, negE, ph1, ph1, ph1]
  rw [PT h _ _ ((cycGroup k h).mul a b).isLt, neg_zero, add_zero, transP]
  unfold carry
  split
  · have l : a.val+b.val-2*k < 2*k := by omega
    have e := periodic h (T h f) (a.val+b.val-2*k)
    rw [show 2*k+(a.val+b.val-2*k) = a.val+b.val by omega, PTn, PT h _ _ l] at e
    simpa using e
  · rw [PT h _ _ (by omega), mul_zero]

lemma oneX (a : CycEven k) : extractBar1 (cycResData k h) (cycSgnCocycle k) a =
    Int.ofNat (a.val%2) := (ph1 h S a).trans (sumSign h _ a.isLt.le)

lemma q2 (u : (cycResData k h).P2) :
    cycSgnCocycle k ((cycResData k h).s2 u) = zgEval (Q h S) u := cQ h S u

lemma eval3 (p : GroupData (CycEven k)) (hp : IsGroup _ p)
    (L : CycEven k → CycEven k → ZG (CycEven k))
    (l : ∀ f a b, zgEval f (L a b) = f p.one * carry a b)
    (u : CycEven k → ℤ) (z : u p.one = 0) (a b c : CycEven k) :
    zgEval u (zgAdd (zgAdd (zgAdd (zgAct p a (L b c))
      (zgNeg (L (p.mul a b) c))) (L a (p.mul b c))) (zgNeg (L a b))) =
      u a * carry b c := by
  simp only [addE, negE, actE, l, hp.mul_one, z, zero_mul, neg_zero, add_zero]

lemma threeX (a b c : CycEven k) :
    extractBar3 (cycGroup k h) (cycResData k h) (cycSgnCocycle k) a b c =
      Int.ofNat (a.val%2) * carry b c := by
  let p := cycGroup k h
  let L : CycEven k → CycEven k → ZG (CycEven k) := barPhi2 p (cycResData k h)
  unfold extractBar3 barPhi3
  rw [q2]
  exact (eval3 p (cg h) L (ph2 h) (Q h S) rfl a b c).trans
    (congrArg (· * carry b c) (sumSign h _ a.isLt.le))

lemma killN (u : ZG (CycEven k)) : cycSgnCocycle k ((cycResData k h).d2 u) = 0 := by
  change zgEval S _ = _
  erw [cN, sumSign h _ le_rfl, Nat.mul_mod_right, Nat.cast_zero, zeroE]

lemma twice (u : ZG (CycEven k)) :
    2 * cycSgnCocycle k u = -cycSgnCocycle k ((cycResData k h).d3 u) := by
  change 2 * zgEval S u = -zgEval S _
  have s : S (C h 1) = -1 := by rw [S, cv h 1 (by omega)]; rfl
  have E : D h S = fun a => -2 * S a := by
    funext a
    rw [D, sm, s]; ring
  erw [cD, E, scaleE]
  ring

lemma oddSum (F H : CycEven k → ℤ) (t : CycEven k)
    (e : ∀ b, carry b t =
      -F b - F ((cycGroup k h).mul t b) + H ((cycGroup k h).mul t b) - H b)
    (v : t.val = 1) : False := by
  let L := (cycGroup k h).mul t
  have B (i : ℕ) : P h (fun a => carry a t) i =
      -P h F i - P h (fun a => F (L a)) i + P h (fun a => H (L a)) i - P h H i := by
    induction i with
    | zero => simp [P0]
    | succ i ih =>
      simp only [Ps, ih]
      rw [e]
      unfold L
      omega
  have J : (fun a => carry a t) = T h (fun _ => 1) := by
    funext a
    simp only [carry, T]
    split_ifs <;> omega
  have u := B (2*k)
  unfold L at u
  rw [invP, invP, J, PTn] at u
  omega

lemma no3 (H : CycEven k → CycEven k → ℤ)
    (e : ∀ a b c, extractBar3 (cycGroup k h) (cycResData k h) (cycSgnCocycle k) a b c =
      barDelta2 (cycGroup k h) (cycSgnMod k) H a b c) : False := by
  let t := C h 1
  have v : t.val = 1 := cv h 1 (by omega)
  apply oddSum h (fun b => H b t) (H t) t _ v
  intro b
  have r := e t b t
  rw [threeX, v] at r
  change 1 * carry b t = intSgn (t.val : ℤ) * H b t + -H ((cycGroup k h).mul t b) t +
    H t ((cycGroup k h).mul b t) + -H t b at r
  have l : (cycGroup k h).mul b t = (cycGroup k h).mul t b := by
    apply Fin.ext; simp [cycGroup, Nat.add_comm]
  rw [l, v, show intSgn ((1 : ℕ) : ℤ) = -1 from rfl, one_mul, neg_one_mul] at r
  exact r

lemma negH : IsGHom (cycResData k h).m2 (cycSgnMod k) (fun u => -cycSgnCocycle k u) := by
  constructor
  · intro x y
    change -zgEval S (zgAdd x y) = -zgEval S x + -zgEval S y
    erw [addE]; ring
  · intro a x
    change -cycSgnCocycle k ((cycResData k h).m1.act a x) = S a * -cycSgnCocycle k x
    erw [(cH h).2]
    exact (mul_neg (S a) (cycSgnCocycle k x)).symm

lemma torsion3 (a b c : CycEven k) :
    2 * extractBar3 (cycGroup k h) (cycResData k h) (cycSgnCocycle k) a b c =
      barDelta2 (cycGroup k h) (cycSgnMod k)
        (extractBar2 (cycGroup k h) (cycResData k h) (fun u => -cycSgnCocycle k u)) a b c := by
  refine (twice h (barPhi3 (cycGroup k h) (cycResData k h) a b c)).trans ?_
  rw [lift3 (cg h) (cR h)]
  exact map2 (cR h).isMod2 (cM h) (negH h) _ a b c

end
end BarProof

open BarProof

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_296247.main := by
  refine ⟨fun _ _ _ _ => sq, ?_, ?_, ?_⟩
  · intro G M p m R g h r
    refine ⟨⟨r.eps_sM1 1, lift1 r, lift2 g r, lift3 g r⟩,
      ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro c t z a b
      unfold extractBar1
      rw [← map1 r.isMod1 h t, ← lift2 g r, z]
    · intro c t z a b c'
      unfold extractBar2
      rw [← map2 r.isMod2 h t, ← lift3 g r, z]
    · intro c t z a b c' d
      unfold extractBar3
      rw [← map3 r.isMod3 h t, ← lift4 g r, z]
    · intro b t x
      simp only [extractBar1, lift1 r, map0 r.isMod0 h t]
    · intro b t x y
      simp only [extractBar2, lift2 g r, map1 r.isMod1 h t]
      rfl
    · intro b t x y z
      simp only [extractBar3, lift3 g r, map2 r.isMod2 h t]
      rfl
    · intro S s e0 e1 e2 ep d1 d2 a0 b0 a1 b1
      let F : S.P0 → R.P0 := fun x => e0 ▸ x
      let H : S.P1 → R.P1 := fun x => e1 ▸ x
      let K : S.P2 → R.P2 := fun x => e2 ▸ x
      have t0 : IsGHom S.m0 R.m0 F := ⟨b0, a0⟩
      have t1 : IsGHom S.m1 R.m1 H := ⟨b1, a1⟩
      change ∀ x, F (S.d1 x) = R.d1 (H x) at d1
      change ∀ x, H (S.d2 x) = R.d2 (K x) at d2
      let w := gSub R.m0 (barPhi0 R) (F (barPhi0 S))
      let u := R.s0 w
      have du : R.d1 u = w := by
        have E : R.eps (barPhi0 R) = R.eps (F (barPhi0 S)) :=
          (r.eps_sM1 1).trans ((s.eps_sM1 1).symm.trans (ep _))
        have l := r.h0 w
        rw [show R.eps w = 0 from epsSub r E, r.sM1_zero] at l
        exact az r.isMod0 l
      let y := fun a => gSub R.m1 (barPhi1 R a) (H (barPhi1 S a))
      let v := fun a => gSub R.m1 (y a) (barDelta0 R.m1 u a)
      have dv (a : G) : R.d2 (R.s1 (v a)) = v a := by
        have E : R.d1 (v a) = R.m0.zero := by
          simp only [v, y, diff r.isMod1 r.isMod0 r.d1_hom, lift1 r, ← d1,
            lift1 s, map0 s.isMod0 r.isMod0 t0, map0 r.isMod1 r.isMod0 r.d1_hom,
            du, w, sub0 r.isMod0]
          rw [gSub, r.isMod0.add_comm, r.isMod0.add_left_neg]
        have l := r.h1 (v a)
        rw [E, r.s0_zero] at l
        exact az r.isMod1 l
      constructor
      · intro c t z
        refine ⟨c u, fun a => ?_⟩
        have l := z (R.s1 (v a))
        rw [dv] at l
        simp only [v, y, diff r.isMod1 h t, map0 r.isMod1 h t] at l
        exact cancel h l
      · intro c t z
        refine ⟨fun a => c (R.s1 (v a)), fun a b => ?_⟩
        let q := gSub R.m2 (barPhi2 p R a b) (K (barPhi2 p S a b))
        let X := gSub R.m2 q (barDelta1 p R.m2 (fun i => R.s1 (v i)) a b)
        have E : R.d2 X = R.m1.zero := by
          simp only [X, q, diff r.isMod2 r.isMod1 r.d2_hom, lift2 g r, ← d2,
            lift2 g s, map1 s.isMod1 r.isMod1 t1, map1 r.isMod2 r.isMod1 r.d2_hom, dv]
          unfold v
          rw [sub1 r.isMod1, (sq g r.isMod1).1, show ∀ x, gSub R.m1 x R.m1.zero = x by
            intro x; let := ag r.isMod1; exact sub_zero x]
          unfold y
          rw [sub1 r.isMod1, gSub, r.isMod1.add_comm, r.isMod1.add_left_neg]
        have l := r.h2 X
        rw [E, r.s1_zero] at l
        have e : c X = m.zero := by rw [← az r.isMod2 l]; exact z _
        simp only [X, q, diff r.isMod2 h t, map1 r.isMod2 h t] at e
        exact cancel h e
  · refine ⟨pgG, pgM, pgR, pgH, pgX, ?_, ?_⟩
    · intro a b c
      unfold extractBar2
      rw [← map2 pgR.isMod2 pgM pgH, ← lift3 pgG pgR]
      rfl
    · intro j
      constructor
      · rintro ⟨h, e⟩
        have u := e (0,1) (2,0)
        have v := e (2,0) (0,1)
        rw [pgX] at u v
        change j * 2 = 1 * h (2,0) + -h (2,1) + h (0,1) at u
        change j * 0 = 1 * h (0,1) + -h (2,1) + h (2,0) at v
        omega
      · rintro rfl
        refine ⟨fun _ => 0, fun a b => ?_⟩
        change 0 * _ = intSgn a.1 * 0 + -0 + 0
        simp
  · intro k h
    refine ⟨cg h, cM h, cR h, cH h, killN h, oneX h, ?_, ?_, ?_, threeX h,
      ?_, fun ⟨H,e⟩ => no3 h H e, ⟨_, torsion3 h⟩⟩
    · intro a b
      unfold extractBar1
      rw [← map1 (cR h).isMod1 (cM h) (cH h), ← lift2 (cg h) (cR h)]
      exact killN h _
    · rintro ⟨u,e⟩
      have l := e (C h 1)
      rw [oneX, cv h 1 (by omega)] at l
      change 1 = intSgn ((C h 1).val : ℤ) * u + -u at l
      rw [cv h 1 (by omega), show intSgn ((1 : ℕ) : ℤ) = -1 from rfl] at l
      omega
    · refine ⟨-1, fun a => ?_⟩
      rw [oneX]
      change 2 * ((a.val%2 : ℕ) : ℤ) = intSgn a.val * -1 + -(-1)
      unfold intSgn; split <;> omega
    · intro a b c d
      have t : IsGHom (cycResData k h).m3 (cycSgnMod k) (cycSgnCocycle k) := cH h
      unfold extractBar3
      rw [← map3 (cR h).isMod3 (cM h) t, ← lift4 (cg h) (cR h)]
      exact killN h _
