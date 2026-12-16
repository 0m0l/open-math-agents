import OMAStatements.S_mo_322007
import Mathlib

-- Problem: mo-322007
-- Upstream: https://mathoverflow.net/questions/322007
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_322007
open OMA.S_mo_322007
variable {R S K : Type} {A : S_mo_322007.CommRing R} {B : S_mo_322007.CommRing S}

abbrev cr (C : S_mo_322007.CommRing R) : _root_.CommRing R :=
  letI : Add R := ⟨C.add⟩
  letI : Mul R := ⟨C.mul⟩
  letI : Neg R := ⟨C.neg⟩
  letI : Zero R := ⟨C.zero⟩
  letI : One R := ⟨C.one⟩
  CommRing.ofMinimalAxioms C.add_assoc C.zero_add C.add_left_neg C.mul_assoc C.mul_comm C.one_mul C.left_distrib

abbrev ag {T : Type} (z : T) (a : T → T → T) (n : T → T)
    (ass : ∀ x y w, a (a x y) w = a x (a y w)) (com : ∀ x y, a x y = a y x)
    (za : ∀ x, a z x = x) (na : ∀ x, a (n x) x = z) : AddCommGroup T :=
  letI : Zero T := ⟨z⟩
  letI : Add T := ⟨a⟩
  letI : Neg T := ⟨n⟩
  { 
  zero := z
  add := a
  neg := n
  add_assoc := ass
  add_comm := com
  zero_add := za
  add_zero x := (com x z).trans (za x)
  neg_add_cancel := na
  nsmul := nsmulRec
  zsmul := zsmulRec }

abbrev mg (M : RModule A) := ag M.zero M.add M.neg M.add_assoc M.add_comm M.zero_add M.add_left_neg

variable (φ : S_mo_322007.RingHom A B) (M : RModule A)
abbrev T := TensorProd A B φ M
abbrev mk : TensorExpr M.carrier S → T φ M := @Quot.mk _ (TensorRel A B φ M)
def plus : T φ M → T φ M → T φ M :=
  Quot.lift (fun x => Quot.lift (fun y => mk φ M (.add x y))
    (fun _ _ h => Quot.sound (.add_congr (.refl _) h)))
    (fun _ _ h => funext (Quot.ind fun _ => Quot.sound (.add_congr h (.refl _))))
def minus : T φ M → T φ M :=
  Quot.lift (fun x => mk φ M (.neg x)) (fun _ _ h => Quot.sound (.neg_congr h))

instance tg : AddCommGroup (T φ M) :=
  ag (mk φ M .zero) (plus φ M) (minus φ M)
    (Quot.ind fun _ => Quot.ind fun _ => Quot.ind fun _ => Quot.sound (.add_assoc _ _ _))
    (Quot.ind fun _ => Quot.ind fun _ => Quot.sound (.add_comm _ _))
    (Quot.ind fun _ => Quot.sound (.zero_add _))
    (Quot.ind fun _ => Quot.sound (.add_left_neg _))

def pureT (m : M.carrier) (s : S) : T φ M := mk φ M (.pure m s)
lemma pl (m n : M.carrier) (s : S) :
    pureT φ M (M.add m n) s = pureT φ M m s + pureT φ M n s :=
  Quot.sound (TensorRel.pure_add_left (φ := φ) (M := M) m n s)
lemma pr (m : M.carrier) (s t : S) :
    pureT φ M m (B.add s t) = pureT φ M m s + pureT φ M m t :=
  Quot.sound (TensorRel.pure_add_right (φ := φ) (M := M) m s t)
lemma ps (r : R) (m : M.carrier) (s : S) :
    pureT φ M (M.smul r m) s = pureT φ M m (B.mul (φ.toFun r) s) :=
  Quot.sound (TensorRel.pure_smul (φ := φ) (M := M) r m s)

variable {D : Type} [AddCommGroup D]
def ev (e : M.carrier → S → D) : TensorExpr M.carrier S → D
  | .zero => 0
  | .pure m s => e m s
  | .add x y => ev e x + ev e y
  | .neg x => - ev e x

def liftT (e : M.carrier → S → D)
    (l : ∀ m n s, e (M.add m n) s = e m s + e n s)
    (r : ∀ m s t, e m (B.add s t) = e m s + e m t)
    (b : ∀ a m s, e (M.smul a m) s = e m (B.mul (φ.toFun a) s)) : T φ M → D :=
  Quot.lift (ev M e) (by
    intro x y h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ i j => exact i.trans j
    | add_congr _ _ i j => exact congrArg₂ (· + ·) i j
    | neg_congr _ i => exact congrArg Neg.neg i
    | add_assoc => exact add_assoc _ _ _
    | add_comm => exact add_comm _ _
    | zero_add => exact zero_add _
    | add_left_neg => exact neg_add_cancel _
    | pure_add_left => exact l _ _ _
    | pure_add_right => exact r _ _ _
    | pure_smul => exact b _ _ _)


variable {φ M}
structure Coord (φ : S_mo_322007.RingHom A B) where
  c : S → R
  add : ∀ s t, c (B.add s t) = A.add (c s) (c t)
  mul : ∀ a s, c (B.mul (φ.toFun a) s) = A.mul a (c s)

def proj (p : Coord φ) (M : RModule A) : T φ M → M.carrier :=
  letI := mg M
  liftT φ M (fun m s => M.smul (p.c s) m)
    (fun _ _ _ => M.smul_add _ _ _)
    (by intro m s t; rw [p.add, M.add_smul]; rfl)
    (by intro a m s; rw [p.mul, A.mul_comm, M.mul_smul])

lemma natural (p : Coord φ) {N : RModule A} (f : RLinearMap M N) (x : T φ M) :
    f.toFun (proj p M x) = proj p N (tensorMap A B φ f x) := by
  let := mg M
  let := mg N
  let g : M.carrier →+ N.carrier := AddMonoidHom.mk' f.toFun f.map_add
  induction x using Quot.ind with
  | _ e =>
    change g (ev M (fun m s => M.smul (p.c s) m) e) =
      ev N (fun m s => N.smul (p.c s) m) (tensorExprMap f e)
    induction e with
    | pure => exact f.map_smul _ _
    | _ => simp only [tensorExprMap, ev, map_zero, map_add, map_neg, *]

def termT (M : RModule A) (p : Coord φ) (s : S) : T φ M →+ T φ M :=
  letI := mg M
  let g : M.carrier →+ T φ M := AddMonoidHom.mk' (fun m => pureT φ M m s)
    (fun m n => pl φ M m n s)
  AddMonoidHom.mk' (fun x => g (proj p M x))
    (Quot.ind fun _ => Quot.ind fun _ => map_add g _ _)

lemma flatCriterion (p q : ℕ → Coord φ) (u v : ℕ → S)
    (h : ∀ s : S, ∃ d : ℕ, ∀ n ≥ d,
      rSum B n (fun i => B.add (B.mul (φ.toFun ((p i).c s)) (u i))
        (B.mul (φ.toFun ((q i).c s)) (v i))) = s) : IsFlatRingHom A B φ := by
  intro L N f hf x y he
  have eq (a : Coord φ) : proj a L x = proj a L y := by
    apply hf
    rw [natural, natural, he]
  let g (n : ℕ) : T φ L →+ T φ L :=
    ∑ i ∈ Finset.range n, (termT L (p i) (u i) + termT L (q i) (v i))
  have recov (z : T φ L) : ∃ d : ℕ, ∀ n ≥ d, g n z = z := by
    induction z using Quot.ind with
    | _ e =>
      induction e with
      | zero => exact ⟨0, fun n _ => map_zero (g n)⟩
      | add a b ia ib =>
        obtain ⟨j,hj⟩ := ia
        obtain ⟨k,hk⟩ := ib
        refine ⟨j+k, fun n hn => ?_⟩
        change g n (mk φ L a + mk φ L b) = mk φ L a + mk φ L b
        rw [map_add, hj n (by omega), hk n (by omega)]
      | neg a ia =>
        obtain ⟨j,hj⟩ := ia
        refine ⟨j, fun n hn => ?_⟩
        change g n (-mk φ L a) = -mk φ L a
        rw [map_neg, hj n hn]
      | pure m s =>
        obtain ⟨j,hj⟩ := h s
        refine ⟨j, fun n hn => ?_⟩
        let w i := B.add (B.mul (φ.toFun ((p i).c s)) (u i))
          (B.mul (φ.toFun ((q i).c s)) (v i))
        have aux (k : ℕ) : g k (pureT φ L m s) = pureT φ L m (rSum B k w) := by
          induction k with
          | zero =>
            have hz := pr φ L m B.zero B.zero
            rw [B.zero_add] at hz
            simp only [g, Finset.range_zero, Finset.sum_empty, AddMonoidHom.zero_apply, rSum]
            exact (add_left_cancel (show pureT φ L m B.zero + 0 = _ from
              (add_zero _).trans hz))
          | succ k ih =>
            unfold g at *
            rw [Finset.sum_range_succ, AddMonoidHom.add_apply, ih, rSum, pr,
              AddMonoidHom.add_apply]
            unfold w
            rw [pr, ← ps, ← ps]
            rfl
        exact (aux n).trans (congrArg (pureT φ L m) (hj n hn))
  obtain ⟨j,hj⟩ := recov x
  obtain ⟨k,hk⟩ := recov y
  rw [← hj (j+k) (by omega), ← hk (j+k) (by omega)]
  suffices ∀ i, g i x = g i y from this _
  intro i
  induction i with
  | zero => simp [g]
  | succ i ih =>
    unfold g at *
    simp only [Finset.sum_range_succ, AddMonoidHom.add_apply, ih]
    apply congrArg (fun z => (g i y) + z)
    exact congrArg₂ (· + ·) (congrArg (fun m => pureT φ L m (u i)) (eq (p i)))
      (congrArg (fun m => pureT φ L m (v i)) (eq (q i)))


lemma az (C : S_mo_322007.CommRing R) (a : R) : C.add a C.zero = a :=
  (C.add_comm _ _).trans (C.zero_add _)
lemma zm (C : S_mo_322007.CommRing R) (a : R) : C.mul C.zero a = C.zero := by
  let _ := cr C
  exact zero_mul a
lemma mz (C : S_mo_322007.CommRing R) (a : R) : C.mul a C.zero = C.zero :=
  (C.mul_comm _ _).trans (zm C a)

lemma singleSum (C : S_mo_322007.CommRing R) (g : ℕ → R) (j : ℕ)
    (h : ∀ i, i ≠ j → g i = C.zero) (n : ℕ) :
    rSum C n g = if j < n then g j else C.zero := by
  induction n with
  | zero => simp [rSum]
  | succ n ih =>
    rw [rSum, ih]
    by_cases hn : n = j
    · subst n; simp [C.zero_add]
    · rw [h n hn, az, if_congr (show j < n ↔ j < n + 1 by omega) rfl rfl]

def mono (C : S_mo_322007.CommRing R) (j : ℕ) (a : R) : Poly C :=
  ⟨fun i => if i = j then a else C.zero, j+1, fun i hi => if_neg (by omega)⟩

lemma monomul (C : S_mo_322007.CommRing R) (j : ℕ) (a : R) (p : Poly C) (i : ℕ) :
    ((polyRing C).mul (mono C j a) p).val i =
      if j < i+1 then C.mul a (p.val (i-j)) else C.zero := by
  change rSum C (i+1) (fun k => C.mul (if k = j then a else C.zero) (p.val (i-k))) = _
  rw [singleSum C _ j]
  · simp
  · intro k hk; simp [hk, zm]

variable (F : BaseField K)
lemma chartAct (a : Poly2 F) (s : ChartRing F) (i : ℕ) :
    let t := (chartRing F).mul ((piFlatRingHom F).toFun a) s
    (t.c0.val i = (poly2Ring F).mul a (s.c0.val i)) ∧
    (t.c1.val i = (poly2Ring F).mul a (s.c1.val i)) := by
  let P := polyRing (poly2Ring F)
  let c := mono (poly2Ring F) 0 a
  change (P.add (P.mul c s.c0) (P.mul (P.mul P.zero s.c1) (ellipticCubic F))).val i = _ ∧
    (P.add (P.mul c s.c1) (P.mul P.zero s.c0)).val i = _
  rw [zm, zm, az, zm, az]
  simp only [P, c, monomul, Nat.zero_lt_succ, if_true, Nat.sub_zero, and_self]

def coord0 (i : ℕ) : Coord (piFlatRingHom F) where
  c s := s.c0.val i
  add _ _ := rfl
  mul a s := (chartAct F a s i).1
def coord1 (i : ℕ) : Coord (piFlatRingHom F) where
  c s := s.c1.val i
  add _ _ := rfl
  mul a s := (chartAct F a s i).2

lemma sumComp (g : ℕ → ChartRing F) (i n : ℕ) :
    (rSum (chartRing F) n g).c0.val i = rSum (poly2Ring F) n (fun j => (g j).c0.val i) ∧
    (rSum (chartRing F) n g).c1.val i = rSum (poly2Ring F) n (fun j => (g j).c1.val i) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact ⟨congrArg (fun a => (poly2Ring F).add a ((g n).c0.val i)) ih.1,
      congrArg (fun a => (poly2Ring F).add a ((g n).c1.val i)) ih.2⟩


lemma recoverCoeff (C : S_mo_322007.CommRing R) (p : Poly C) (i n : ℕ)
    (hn : ∀ k ≥ n, p.val k = C.zero) (g : ℕ → R)
    (hg : ∀ j, g j = C.mul (p.val j) ((mono C j C.one).val i)) :
    rSum C n g = p.val i := by
  rw [singleSum C _ i]
  · split
    · rw [hg, C.mul_comm]; simp [mono, C.one_mul]
    · exact (hn i (by omega)).symm
  · intro j hj
    rw [hg]; simp [mono, Ne.symm hj, mz]

lemma flat : IsFlatRingHom (poly2Ring F) (chartRing F) (piFlatRingHom F) := by
  let C := poly2Ring F
  let u (j : ℕ) : ChartRing F := ⟨mono C j C.one, (poly3Ring F).zero⟩
  let v (j : ℕ) : ChartRing F := ⟨(poly3Ring F).zero, mono C j C.one⟩
  apply flatCriterion (coord0 F) (coord1 F) u v
  intro s
  obtain ⟨a,ha⟩ := s.c0.property
  obtain ⟨b,hb⟩ := s.c1.property
  refine ⟨a+b, fun n hn => ?_⟩
  let t (j : ℕ) := (chartRing F).mul ((piFlatRingHom F).toFun (s.c0.val j)) (u j)
  let w (j : ℕ) := (chartRing F).mul ((piFlatRingHom F).toFun (s.c1.val j)) (v j)
  let g j := (chartRing F).add (t j) (w j)
  change rSum (chartRing F) n g = s
  suffices (rSum (chartRing F) n g).c0 = s.c0 ∧ (rSum (chartRing F) n g).c1 = s.c1 by
    exact congrArg₂ ChartRing.mk this.1 this.2
  constructor <;> apply Subtype.ext <;> funext i
  · rw [(sumComp F g i n).1]
    apply recoverCoeff C s.c0 i n (fun k hk => ha k (by omega))
    intro j
    change C.add ((t j).c0.val i) ((w j).c0.val i) = _
    unfold t w
    rw [(chartAct F _ _ _).1, (chartAct F _ _ _).1]
    exact (congrArg (C.add _) (mz C (s.c1.val j))).trans (az C _)
  · rw [(sumComp F g i n).2]
    apply recoverCoeff C s.c1 i n (fun k hk => hb k (by omega))
    intro j
    change C.add ((t j).c1.val i) ((w j).c1.val i) = _
    unfold t w
    rw [(chartAct F _ _ _).2, (chartAct F _ _ _).2]
    exact (congrArg (fun z => C.add z _) (mz C (s.c0.val j))).trans (C.zero_add _)


def regular (C : S_mo_322007.CommRing R) : RModule C where
  carrier := R
  zero := C.zero
  add := C.add
  neg := C.neg
  smul := C.mul
  add_assoc := C.add_assoc
  add_comm := C.add_comm
  zero_add := C.zero_add
  add_left_neg := C.add_left_neg
  smul_add := C.left_distrib
  add_smul := by let _ := cr C; exact fun _ _ _ => add_mul _ _ _
  mul_smul := C.mul_assoc
  one_smul := C.one_mul

def kernelMod (C : S_mo_322007.CommRing R) (c : R → K) (z : K)
    (hz : c C.zero = z)
    (ha : ∀ a b, c a = z → c b = z → c (C.add a b) = z)
    (hn : ∀ a, c a = z → c (C.neg a) = z)
    (hm : ∀ a b, c b = z → c (C.mul a b) = z) : RModule C where
  carrier := {a // c a = z}
  zero := ⟨_,hz⟩
  add a b := ⟨_,ha _ _ a.2 b.2⟩
  neg a := ⟨_,hn _ a.2⟩
  smul a b := ⟨_,hm a _ b.2⟩
  add_assoc _ _ _ := Subtype.ext (C.add_assoc _ _ _)
  add_comm _ _ := Subtype.ext (C.add_comm _ _)
  zero_add _ := Subtype.ext (C.zero_add _)
  add_left_neg _ := Subtype.ext (C.add_left_neg _)
  smul_add _ _ _ := Subtype.ext (C.left_distrib _ _ _)
  add_smul a b m := Subtype.ext ((regular C).add_smul a b m.val)
  mul_smul _ _ _ := Subtype.ext (C.mul_assoc _ _ _)
  one_smul _ := Subtype.ext (C.one_mul _)

lemma obstruction (φ : S_mo_322007.RingHom A B) (C : S_mo_322007.CommRing K)
    (c d : R → K) (e : S → K)
    (hz : c A.zero = C.zero)
    (ha : ∀ a b, c (A.add a b) = C.add (c a) (c b))
    (hn : ∀ a, c (A.neg a) = C.neg (c a))
    (hm : ∀ a b, c (A.mul a b) = C.mul (c a) (c b))
    (da : ∀ a b, d (A.add a b) = C.add (d a) (d b))
    (dm : ∀ a b, c b = C.zero → d (A.mul a b) = C.mul (c a) (d b))
    (ea : ∀ a b, e (B.add a b) = C.add (e a) (e b))
    (em : ∀ a s, e (B.mul (φ.toFun a) s) = C.mul (c a) (e s))
    (x y : R) (u : S) (hx : c x = C.zero) (hy : c y = C.zero)
    (he : B.mul (φ.toFun x) u = φ.toFun y)
    (hd : C.mul (d x) (e u) ≠ C.mul (d y) (e B.one)) :
    ¬ IsFlatRingHom A B φ := by
  let _ := cr C
  let L := kernelMod A c C.zero hz
    (by intro a b h k; rw [ha,h,k,C.zero_add])
    (by intro a h; rw [hn,h]; exact neg_zero)
    (by intro a b h; rw [hm,h,mz])
  let f : RLinearMap L (regular A) :=
    ⟨fun m => m.val, fun _ _ => rfl, fun _ _ => rfl⟩
  let g : T φ L → K := liftT φ L (fun m s => C.mul (d m.val) (e s))
    (by
      intro m n s
      change C.mul (d (A.add m.val n.val)) _ = _
      rw [da]; exact add_mul _ _ _)
    (by intro m s t; rw [ea]; exact C.left_distrib _ _ _)
    (by
      intro a m s
      change C.mul (d (A.mul a m.val)) _ = _
      rw [dm a m.val m.property, em, C.mul_comm (c a), C.mul_assoc])
  intro h
  apply hd
  change g (pureT φ L ⟨x,hx⟩ u) = g (pureT φ L ⟨y,hy⟩ B.one)
  apply congrArg g
  apply h L (regular A) f (fun _ _ h' => Subtype.ext h')
  have aux (a : R) (s : S) :
      pureT φ (regular A) a s = pureT φ (regular A) A.one (B.mul (φ.toFun a) s) := by
    have hh := ps φ (regular A) a A.one s
    change pureT φ (regular A) (A.mul a A.one) s = _ at hh
    rwa [A.mul_comm, A.one_mul] at hh
  change pureT φ (regular A) x u = pureT φ (regular A) y B.one
  rw [aux x, aux y, he, B.mul_comm, B.one_mul]

def constC (p : Poly2 F) := (p.val 0).val 0
def coeffY (p : Poly2 F) := (p.val 1).val 0

lemma ctMul (C : S_mo_322007.CommRing R) (a b : Poly C) :
    ((polyRing C).mul a b).val 0 = C.mul (a.val 0) (b.val 0) :=
  C.zero_add _

lemma cm (a b : Poly2 F) :
    constC F ((poly2Ring F).mul a b) = F.mul (constC F a) (constC F b) := by
  unfold constC poly2Ring
  rw [ctMul]
  exact ctMul (baseFieldRing F) _ _

lemma dmY (a b : Poly2 F) (h : constC F b = F.zero) :
    coeffY F ((poly2Ring F).mul a b) = F.mul (constC F a) (coeffY F b) := by
  let P := poly1Ring F
  let C := baseFieldRing F
  change C.add ((P.add P.zero (P.mul (a.val 0) (b.val 1))).val 0)
    ((P.mul (a.val 1) (b.val 0)).val 0) = _
  rw [P.zero_add]
  change C.add (((polyRing C).mul _ _).val 0) (((polyRing C).mul _ _).val 0) = _
  change (b.val 0).val 0 = C.zero at h
  rw [ctMul, ctMul, h, mz, az]
  rfl


lemma nonflat : ¬ IsFlatRingHom (poly2Ring F) (chartRing F) (piNonFlatRingHom F) := by
  let P := poly1Ring F
  let a := shiftPoly1 F 1 P.one
  let x := mono P 0 a
  let y := mono P 1 P.one
  let f := piFlatRingHom F
  let b := blowUpRingHom F
  have bx : b.toFun x = x := by
    apply Subtype.ext
    funext j
    apply Subtype.ext
    funext i
    change (shiftPoly1 F j (x.val j)).val i = (x.val j).val i
    cases j with
    | zero => simp [shiftPoly1]
    | succ j =>
      change (if j+1 ≤ i then F.zero else F.zero) = F.zero
      simp
  have by' : b.toFun y = (poly2Ring F).mul x y := by
    apply Subtype.ext
    funext j
    change shiftPoly1 F j (y.val j) = ((polyRing P).mul (mono P 0 a) y).val j
    rw [monomul, if_pos (Nat.zero_lt_succ j), Nat.sub_zero]
    by_cases hj : j = 1
    · subst j
      change a = P.mul a P.one
      rw [P.mul_comm, P.one_mul]
    · have hy : y.val j = P.zero := if_neg hj
      rw [hy, mz]
      apply Subtype.ext
      funext i
      change (if j ≤ i then F.zero else F.zero) = F.zero
      simp
  apply obstruction (piNonFlatRingHom F) (baseFieldRing F) (constC F) (coeffY F)
      (fun s => constC F (s.c0.val 0)) rfl (fun _ _ => rfl) (fun _ => rfl)
      (cm F) (fun _ _ => rfl) (dmY F) (fun _ _ => rfl) _ x y (f.toFun y) rfl rfl
  · change (chartRing F).mul (f.toFun (b.toFun x)) (f.toFun y) = f.toFun (b.toFun y)
    rw [bx, by', f.map_mul]
  · change (baseFieldRing F).mul (baseFieldRing F).zero _ ≠ F.mul F.one F.one
    rw [zm, F.one_mul]
    exact F.zero_ne_one
  · intro p s
    change constC F (((chartRing F).mul ((piFlatRingHom F).toFun (b.toFun p)) s).c0.val 0) = _
    rw [(chartAct F (b.toFun p) s 0).1, cm]
    rfl


abbrev V (F : BaseField K) := {v : K × K × K // v.1 ≠ F.zero ∨ v.2.1 ≠ F.zero ∨ v.2.2 ≠ F.zero}
abbrev U (F : BaseField K) := {v : K × K // v.1 ≠ F.zero ∨ v.2 ≠ F.zero}

lemma nzdiv : let _ := cr (baseFieldRing F); NoZeroDivisors K := by
  let _ := cr (baseFieldRing F)
  constructor
  intro a b h
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  have hh : F.inv a * a = 1 := (mul_comm _ _).trans (F.mul_inv_cancel _ ha)
  calc
    b = F.inv a * a * b := by rw [hh, one_mul]
    _ = 0 := by rw [mul_assoc, h, mul_zero]

lemma smooth (x y z : K) (hn : x ≠ F.zero ∨ y ≠ F.zero ∨ z ≠ F.zero)
    (h : onEllipticCurve F x y z) : ellipticJacobianNonZero F x y z := by
  let _ := cr (baseFieldRing F)
  let _ := nzdiv F
  change x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 at hn
  change y*y*z = x*x*x + -(x*(z*z)) at h
  change -(((1+1)+1)*(x*x)) + z*z ≠ 0 ∨ (1+1)*(y*z) ≠ 0 ∨
    y*y + (1+1)*(x*z) ≠ 0
  have ht : (1:K)+1 ≠ 0 := F.two_ne_zero
  by_contra! hh
  obtain ⟨hx,hy,hz⟩ := hh
  have yy : y = 0 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left ht) with e | e
    · exact e
    · simp [e] at hz
      exact hz
  subst y
  have eq : (1+1)*(x*x*x) = 0 := by
    linear_combination h - x * hx
  have xx := (mul_eq_zero.mp eq).resolve_left ht
  simp at xx
  subst x
  simp at hx
  exact hn.elim (fun h' => h' rfl) (fun h' => h'.elim (fun k => k rfl) (fun k => k hx))

lemma qexact {X : Type} (r : X → X → Prop) (hr : Equivalence r) {x y : X}
    (h : Quot.mk r x = Quot.mk r y) : r x y :=
  @Quotient.exact X ⟨r, hr⟩ x y h

lemma invnz (a : K) (ha : a ≠ F.zero) : F.inv a ≠ F.zero := by
  intro h
  have e := F.mul_inv_cancel a ha
  rw [h] at e
  exact F.zero_ne_one ((mz (baseFieldRing F) a).symm.trans e)

lemma revScale {a : K} (ha : a ≠ F.zero) {x y : K} (h : y = F.mul a x) :
    x = F.mul (F.inv a) y := by
  rw [h, ← F.mul_assoc, F.mul_comm (F.inv a), F.mul_inv_cancel _ ha, F.one_mul]

lemma mulnz {a b : K} (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  let _ := cr (baseFieldRing F)
  let _ := nzdiv F
  exact mul_ne_zero ha hb

lemma eq2 : Equivalence (Proj2Rel F) := by
  constructor
  · intro x
    exact ⟨F.one,F.zero_ne_one.symm,(F.one_mul _).symm,(F.one_mul _).symm,(F.one_mul _).symm⟩
  · rintro x y ⟨a,ha,h,k,l⟩
    exact ⟨_,invnz F a ha,revScale F ha h,revScale F ha k,revScale F ha l⟩
  · rintro x y z ⟨a,ha,h,k,l⟩ ⟨b,hb,h',k',l'⟩
    exact ⟨_,mulnz F hb ha,by rw [h',h,F.mul_assoc],by rw [k',k,F.mul_assoc],
      by rw [l',l,F.mul_assoc]⟩

lemma eq1 : Equivalence (Proj1Rel F) := by
  constructor
  · intro x
    exact ⟨F.one,F.zero_ne_one.symm,(F.one_mul _).symm,(F.one_mul _).symm⟩
  · rintro x y ⟨a,ha,h,k⟩
    exact ⟨_,invnz F a ha,revScale F ha h,revScale F ha k⟩
  · rintro x y z ⟨a,ha,h,k⟩ ⟨b,hb,h',k'⟩
    exact ⟨_,mulnz F hb ha,by rw [h',h,F.mul_assoc],by rw [k',k,F.mul_assoc]⟩


lemma atBase (v : V F) (h : basePoint F = Quot.mk (Proj2Rel F) v) :
    v.val.1 = F.zero ∧ v.val.2.1 = F.zero := by
  obtain ⟨a,_,h₁,h₂,_⟩ := qexact _ (eq2 F) h
  exact ⟨h₁.trans (mz (baseFieldRing F) a), h₂.trans (mz (baseFieldRing F) a)⟩

lemma inhabitedE : Nonempty (S_mo_322007.EllipticCurve F) := by
  refine ⟨basePoint F, fun v h => ?_⟩
  obtain ⟨hx,hy⟩ := atBase F v h
  rw [hx,hy]
  let _ := cr (baseFieldRing F)
  change (0:K)*0*v.val.2.2 = 0*0*0 + -(0*(v.val.2.2*v.val.2.2))
  simp

def exceptional (u : Proj1 F) : BlowUpP2 F :=
  ⟨(basePoint F,u), by
    intro v w hv _
    obtain ⟨hx,hy⟩ := atBase F v hv
    rw [hx,hy]
    exact (zm (baseFieldRing F) _).trans (zm (baseFieldRing F) _).symm⟩

lemma ratio {x y a b : K} (hx : x ≠ F.zero) (h : F.mul x b = F.mul y a) :
    a = F.mul (F.mul (F.inv x) a) x ∧ b = F.mul (F.mul (F.inv x) a) y := by
  rw [F.mul_comm y a] at h
  constructor
  · rw [F.mul_assoc, F.mul_comm a x, ← F.mul_assoc, F.mul_comm (F.inv x),
      F.mul_inv_cancel _ hx, F.one_mul]
  · rw [F.mul_assoc, ← h, ← F.mul_assoc, F.mul_comm (F.inv x), F.mul_inv_cancel _ hx, F.one_mul]

lemma direction (v u : U F) (h : F.mul v.val.1 u.val.2 = F.mul v.val.2 u.val.1) :
    Quot.mk (Proj1Rel F) v = Quot.mk (Proj1Rel F) u := by
  apply Quot.sound
  have aux : ∃ t, u.val.1 = F.mul t v.val.1 ∧ u.val.2 = F.mul t v.val.2 := by
    rcases v.property with hv | hv
    · exact ⟨_,ratio F hv h⟩
    · exact ⟨_,(ratio F hv h.symm).symm⟩
  obtain ⟨t,ha,hb⟩ := aux
  refine ⟨t,?_,ha,hb⟩
  intro ht
  subst t
  exact u.property.elim (fun h' => h' (ha.trans (zm (baseFieldRing F) _)))
    (fun h' => h' (hb.trans (zm (baseFieldRing F) _)))

lemma away (q : Proj2 F) (hq : q ≠ basePoint F) :
    ∃ b : BlowUpP2 F, blowUpMap F b = q ∧ ∀ b' : BlowUpP2 F, blowUpMap F b' = q → b' = b := by
  induction q using Quot.ind with
  | _ v =>
    have hv : v.val.1 ≠ F.zero ∨ v.val.2.1 ≠ F.zero := by
      by_contra! h
      obtain ⟨h₁,h₂⟩ := h
      have h₃ := (v.property.resolve_left (not_not.mpr h₁)).resolve_left (not_not.mpr h₂)
      apply hq
      symm
      apply Quot.sound
      exact ⟨_,h₃,h₁.trans (mz (baseFieldRing F) _).symm,
        h₂.trans (mz (baseFieldRing F) _).symm,
        ((F.mul_comm _ F.one).trans (F.one_mul _)).symm⟩
    let u : U F := ⟨(v.val.1,v.val.2.1),hv⟩
    let b : BlowUpP2 F := ⟨(Quot.mk _ v, Quot.mk _ u), by
      intro v' u' h k
      obtain ⟨a,_,ha,hb,_⟩ := qexact _ (eq2 F) h
      obtain ⟨c,_,hc,hd⟩ := qexact _ (eq1 F) k
      rw [ha,hb,hc,hd]
      let _ := cr (baseFieldRing F)
      change a*v.val.1*(c*v.val.2.1) = a*v.val.2.1*(c*v.val.1)
      ring⟩
    refine ⟨b,rfl,fun b' hb' => Subtype.ext (Prod.ext hb' ?_)⟩
    obtain ⟨w,hw⟩ := Quot.exists_rep b'.val.2
    exact hw.symm.trans (direction F u w (b'.property v w hb' hw.symm)).symm

lemma localized (p : Poly2 F) : blowUpLocalized F (embedLaurent1Poly F p) =
    embedLaurent1Poly F ((blowUpRingHom F).toFun p) := by
  apply Subtype.ext
  funext j
  apply Subtype.ext
  funext i
  change (if 0 ≤ i - (j : ℤ) then (p.val j).val (i-j).toNat else F.zero) =
    if 0 ≤ i then (if j ≤ i.toNat then (p.val j).val (i.toNat-j) else F.zero) else F.zero
  have hi : (i - (j : ℤ)).toNat = i.toNat - j := by omega
  rw [hi]
  split_ifs <;> first | rfl | omega


def rationalField : BaseField ℚ where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  mul_inv_cancel _ h := mul_inv_cancel₀ h
  zero_ne_one := zero_ne_one
  two_ne_zero := by norm_num

end OMA.Aux_mo_322007

open OMA.Aux_mo_322007 OMA.S_mo_322007 in
theorem OMA.solution : type_of% @OMA.S_mo_322007.main := by
  refine ⟨⟨ℚ, ⟨rationalField⟩⟩, ?_⟩
  intro K F
  refine ⟨⟨inhabitedE F, smooth F⟩, ⟨away F, ?_, ?_, localized F⟩, ⟨?_, ?_, ?_⟩,
    ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ g h => ⟨g,h⟩⟩,
    flat F, nonflat F⟩
  · intro f
    apply Subtype.ext
    funext j
    apply Subtype.ext
    funext i
    change (f.val j).val (i - -(j : ℤ) - j) = _
    rw [sub_neg_eq_add, add_sub_cancel_right]
  · intro g
    apply Subtype.ext
    funext j
    apply Subtype.ext
    funext i
    change (g.val j).val (i - j - -(j : ℤ)) = _
    rw [sub_neg_eq_add, sub_add_cancel]
  · intro b
    exact ⟨fun x => x.val.1, fun e => ⟨(e,b),rfl⟩,
      fun x => Subtype.ext (Prod.ext rfl x.property.symm), fun _ => rfl⟩
  · intro q hq
    obtain ⟨b,hb,hu⟩ := away F q hq
    exact ⟨fun x => x.val.1, fun e => ⟨(e,b),hb⟩,
      fun x => Subtype.ext (Prod.ext rfl (hu _ x.property).symm), fun _ => rfl⟩
  · exact ⟨fun x => (x.val.1,x.val.2.val.2), fun z => ⟨(z.1,exceptional F z.2),rfl⟩,
      fun x => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext x.property.symm rfl))),
      fun _ => rfl⟩

