import OMAStatements.S_mo_387484
import Mathlib
open OMA.S_mo_387484

namespace OMA.P_mo_387484

instance acg (G : AbGrp) : AddCommGroup G.carrier where
  add := G.add
  zero := G.zero
  neg := G.neg
  sub := fun a b => G.add a (G.neg b)
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := fun a => (G.add_comm a G.zero).trans (G.zero_add a)
  nsmul := nsmul G
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmul G
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := G.add_left_neg
  add_comm := G.add_comm
  sub_eq_add_neg := fun _ _ => rfl

@[simp] theorem ag_add (G : AbGrp) (a b : G.carrier) : G.add a b = a + b := rfl
@[simp] theorem ag_zero (G : AbGrp) : G.zero = 0 := rfl
@[simp] theorem ag_neg (G : AbGrp) (a : G.carrier) : G.neg a = -a := rfl
@[simp] theorem ag_nsmul (G : AbGrp) (n : Nat) (a : G.carrier) : nsmul G n a = n • a := rfl
@[simp] theorem ag_zsmul (G : AbGrp) (k : Int) (a : G.carrier) : zsmul G k a = k • a := rfl

abbrev CRO (R : RingObj) : Prop := Fact (∀ a b, R.mul a b = R.mul b a)

theorem CRO.comm {R : RingObj} [h : CRO R] : ∀ a b, R.mul a b = R.mul b a := h.out

theorem ro_mul_zero (R : RingObj) (a : R.carrier) : R.mul a R.zero = R.zero := by
  have h := R.left_distrib a R.zero R.zero
  simp only [ag_add, ag_zero, add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

instance croRing (R : RingObj) [CRO R] : CommRing R.carrier :=
  { acg R.toAbGrp with
    mul := R.mul
    one := R.one
    mul_assoc := R.mul_assoc
    one_mul := R.one_mul
    mul_one := R.mul_one
    left_distrib := R.left_distrib
    right_distrib := R.right_distrib
    zero_mul := fun a => (CRO.comm _ _).trans (ro_mul_zero R a)
    mul_zero := ro_mul_zero R
    mul_comm := CRO.comm
    npow := fun n x => ringPow R x n
    npow_zero := fun _ => rfl
    npow_succ := fun _ _ => rfl }

@[simp] theorem ro_mul (R : RingObj) [CRO R] (a b : R.carrier) : R.mul a b = a * b := rfl
@[simp] theorem ro_one (R : RingObj) [CRO R] : R.one = 1 := rfl
@[simp] theorem ro_pow (R : RingObj) [CRO R] (x : R.carrier) (n : Nat) : ringPow R x n = x ^ n := rfl

theorem sI_succ (n : Int) : signInt (n + 1) = - signInt n := by
  unfold signInt; split_ifs <;> omega
theorem sI_add (m n : Int) : signInt (m + n) = signInt m * signInt n := by
  unfold signInt; split_ifs <;> omega
theorem sI_cases (n : Int) : signInt n = 1 ∨ signInt n = -1 := by
  unfold signInt; split_ifs <;> simp
@[simp] theorem sI_zero : signInt 0 = 1 := rfl
@[simp] theorem sI_one : signInt 1 = -1 := rfl

section Z
variable (A : ZDGA)

def tr {a b : Int} (h : a = b) (x : (A.deg a).carrier) : (A.deg b).carrier :=
  @Eq.rec Int a (fun x _ => (A.deg x).carrier) x b h

@[simp] theorem rec_tr {a b : Int} (h : a = b) (x : (A.deg a).carrier) :
    @Eq.rec Int a (fun x _ => (A.deg x).carrier) x b h = tr A h x := rfl
@[simp] theorem tr_rfl' {a : Int} (h : a = a) (x : (A.deg a).carrier) : tr A h x = x := rfl
@[simp] theorem tr_tr {a b c : Int} (h1 : a = b) (h2 : b = c) (x : (A.deg a).carrier) :
    tr A h2 (tr A h1 x) = tr A (h1.trans h2) x := by subst h1; subst h2; rfl
@[simp] theorem tr_add {a b : Int} (h : a = b) (x y : (A.deg a).carrier) :
    tr A h (x + y) = tr A h x + tr A h y := by subst h; rfl
@[simp] theorem tr_zero {a b : Int} (h : a = b) : tr A h (0 : (A.deg a).carrier) = 0 := by subst h; rfl
@[simp] theorem tr_neg {a b : Int} (h : a = b) (x : (A.deg a).carrier) :
    tr A h (-x) = - tr A h x := by subst h; rfl
@[simp] theorem tr_nsmul {a b : Int} (h : a = b) (k : Nat) (x : (A.deg a).carrier) :
    tr A h (k • x) = k • tr A h x := by subst h; rfl
@[simp] theorem tr_zsmul {a b : Int} (h : a = b) (k : Int) (x : (A.deg a).carrier) :
    tr A h (k • x) = k • tr A h x := by subst h; rfl
@[simp] theorem d_tr {a b : Int} (h : a = b) (x : (A.deg a).carrier) :
    A.d b (tr A h x) = tr A (congrArg (· + 1) h) (A.d a x) := by subst h; rfl
@[simp] theorem mul_trL {a b : Int} (h : a = b) (c : Int) (x : (A.deg a).carrier) (y : (A.deg c).carrier) :
    A.mul b c (tr A h x) y = tr A (congrArg (· + c) h) (A.mul a c x y) := by subst h; rfl
@[simp] theorem mul_trR {a b : Int} (h : a = b) (c : Int) (x : (A.deg c).carrier) (y : (A.deg a).carrier) :
    A.mul c b x (tr A h y) = tr A (congrArg (c + ·) h) (A.mul c a x y) := by subst h; rfl

def dH (n : Int) : (A.deg n).carrier →+ (A.deg (n + 1)).carrier := AddMonoidHom.mk' (A.d n) (A.d_add n)
def mulLH (m n : Int) (x : (A.deg m).carrier) : (A.deg n).carrier →+ (A.deg (m + n)).carrier :=
  AddMonoidHom.mk' (A.mul m n x) (A.mul_add_left m n x)
def mulRH (m n : Int) (y : (A.deg n).carrier) : (A.deg m).carrier →+ (A.deg (m + n)).carrier :=
  AddMonoidHom.mk' (fun x => A.mul m n x y) (fun a b => A.mul_add_right m n a b y)

@[simp] theorem d_add' (n : Int) (x y : (A.deg n).carrier) : A.d n (x + y) = A.d n x + A.d n y := A.d_add n x y
@[simp] theorem d_zero' (n : Int) : A.d n 0 = 0 := map_zero (dH A n)
@[simp] theorem d_neg' (n : Int) (x : (A.deg n).carrier) : A.d n (-x) = - A.d n x := map_neg (dH A n) x
@[simp] theorem d_nsmul' (n : Int) (k : Nat) (x : (A.deg n).carrier) : A.d n (k • x) = k • A.d n x := map_nsmul (dH A n) k x
@[simp] theorem d_zsmul' (n : Int) (k : Int) (x : (A.deg n).carrier) : A.d n (k • x) = k • A.d n x := map_zsmul (dH A n) k x
@[simp] theorem dd (n : Int) (x : (A.deg n).carrier) : A.d (n + 1) (A.d n x) = 0 := A.d_sq n x
@[simp] theorem mul_addL (m n : Int) (x : (A.deg m).carrier) (y z : (A.deg n).carrier) :
    A.mul m n x (y + z) = A.mul m n x y + A.mul m n x z := A.mul_add_left m n x y z
@[simp] theorem mul_addR (m n : Int) (x y : (A.deg m).carrier) (z : (A.deg n).carrier) :
    A.mul m n (x + y) z = A.mul m n x z + A.mul m n y z := A.mul_add_right m n x y z
@[simp] theorem mul_zero' (m n : Int) (x : (A.deg m).carrier) : A.mul m n x 0 = 0 := map_zero (mulLH A m n x)
@[simp] theorem zero_mul' (m n : Int) (y : (A.deg n).carrier) : A.mul m n 0 y = 0 := map_zero (mulRH A m n y)
@[simp] theorem mul_neg' (m n : Int) (x : (A.deg m).carrier) (y : (A.deg n).carrier) :
    A.mul m n x (-y) = - A.mul m n x y := map_neg (mulLH A m n x) y
@[simp] theorem neg_mul' (m n : Int) (x : (A.deg m).carrier) (y : (A.deg n).carrier) :
    A.mul m n (-x) y = - A.mul m n x y := map_neg (mulRH A m n y) x
@[simp] theorem mul_nsmul' (m n : Int) (k : Nat) (x : (A.deg m).carrier) (y : (A.deg n).carrier) :
    A.mul m n x (k • y) = k • A.mul m n x y := map_nsmul (mulLH A m n x) k y
@[simp] theorem nsmul_mul' (m n : Int) (k : Nat) (x : (A.deg m).carrier) (y : (A.deg n).carrier) :
    A.mul m n (k • x) y = k • A.mul m n x y := map_nsmul (mulRH A m n y) k x
@[simp] theorem mul_zsmul' (m n : Int) (k : Int) (x : (A.deg m).carrier) (y : (A.deg n).carrier) :
    A.mul m n x (k • y) = k • A.mul m n x y := map_zsmul (mulLH A m n x) k y
@[simp] theorem zsmul_mul' (m n : Int) (k : Int) (x : (A.deg m).carrier) (y : (A.deg n).carrier) :
    A.mul m n (k • x) y = k • A.mul m n x y := map_zsmul (mulRH A m n y) k x

theorem assoc' (m n k : Int) (x : (A.deg m).carrier) (y : (A.deg n).carrier) (z : (A.deg k).carrier) :
    A.mul (m + n) k (A.mul m n x y) z = tr A (Int.add_assoc m n k).symm (A.mul m (n + k) x (A.mul n k y z)) := by
  have h := A.mul_assoc m n k x y z
  rw [rec_tr] at h
  rw [← h, tr_tr, tr_rfl']

theorem dmul' (m n : Int) (x : (A.deg m).carrier) (y : (A.deg n).carrier) :
    A.d (m + n) (A.mul m n x y) = tr A (by omega) (A.mul (m + 1) n (A.d m x) y)
      + signInt m • tr A (Int.add_assoc m n 1).symm (A.mul m (n + 1) x (A.d n y)) := by
  have h := A.d_mul m n x y
  simpa using h

theorem one_mul'' (n : Int) (x : (A.deg n).carrier) : A.mul 0 n A.one x = tr A (Int.zero_add n).symm x := by
  have h := A.one_mul n x
  rw [rec_tr] at h
  conv_rhs => rw [← h]
  rw [tr_tr, tr_rfl']

theorem mul_one'' (n : Int) (x : (A.deg n).carrier) : A.mul n 0 x A.one = tr A (Int.add_zero n).symm x := by
  have h := A.mul_one n x
  rw [rec_tr] at h
  conv_rhs => rw [← h]
  rw [tr_tr, tr_rfl']

end Z

def prodAb (G H : AbGrp) : AbGrp where
  carrier := G.carrier × H.carrier
  zero := (0, 0)
  add := fun a b => (a.1 + b.1, a.2 + b.2)
  neg := fun a => (-a.1, -a.2)
  add_assoc := fun a b c => Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add := fun a => Prod.ext (zero_add _) (zero_add _)
  add_left_neg := fun a => Prod.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm := fun a b => Prod.ext (add_comm _ _) (add_comm _ _)

section PA
variable (G H : AbGrp)
def paF : (prodAb G H).carrier →+ G.carrier := AddMonoidHom.mk' (fun z => z.1) (fun _ _ => rfl)
def paS : (prodAb G H).carrier →+ H.carrier := AddMonoidHom.mk' (fun z => z.2) (fun _ _ => rfl)
end PA

def cdeg (A : ZDGA) (n : Int) : AbGrp := prodAb (A.deg n) (A.deg (n + 1))

section CD
variable (A : ZDGA) (n : Int)
@[simp] theorem cdadd (a b : (cdeg A n).carrier) : (cdeg A n).add a b = (a.1 + b.1, a.2 + b.2) := rfl
@[simp] theorem cdzero : (cdeg A n).zero = (0, 0) := rfl
@[simp] theorem cadd1 (a b : (cdeg A n).carrier) : (a + b).1 = a.1 + b.1 := rfl
@[simp] theorem cadd2 (a b : (cdeg A n).carrier) : (a + b).2 = a.2 + b.2 := rfl
@[simp] theorem czero1 : (0 : (cdeg A n).carrier).1 = 0 := rfl
@[simp] theorem czero2 : (0 : (cdeg A n).carrier).2 = 0 := rfl
@[simp] theorem czs1 (k : Int) (a : (cdeg A n).carrier) : (k • a).1 = k • a.1 :=
  map_zsmul (paF (A.deg n) (A.deg (n + 1))) k a
@[simp] theorem czs2 (k : Int) (a : (cdeg A n).carrier) : (k • a).2 = k • a.2 :=
  map_zsmul (paS (A.deg n) (A.deg (n + 1))) k a
end CD

def cd (A : ZDGA) (p : Nat) (n : Int) (z : (cdeg A n).carrier) : (cdeg A (n + 1)).carrier :=
  ((A.deg (n + 1)).add (A.d n z.1) (zsmul (A.deg (n + 1)) (signInt (n + 1)) (nsmul (A.deg (n + 1)) p z.2)),
   A.d (n + 1) z.2)

def cmul (A : ZDGA) (m n : Int) (z : (cdeg A m).carrier) (w : (cdeg A n).carrier) :
    (cdeg A (m + n)).carrier :=
  (A.mul m n z.1 w.1,
   (A.deg ((m + n) + 1)).add (tr A (Int.add_assoc m n 1).symm (A.mul m (n + 1) z.1 w.2))
     (zsmul (A.deg ((m + n) + 1)) (signInt n) (tr A (by omega) (A.mul (m + 1) n z.2 w.1))))

theorem crec (A : ZDGA) {a b : Int} (h : a = b) (z : (cdeg A a).carrier) :
    @Eq.rec Int a (fun x _ => (cdeg A x).carrier) z b h =
      ((tr A h z.1 : (A.deg b).carrier), (tr A (congrArg (· + 1) h) z.2 : (A.deg (b + 1)).carrier)) := by
  subst h; rfl

theorem crec1 (A : ZDGA) {a b : Int} (h : a = b) (z : (cdeg A a).carrier) :
    (@Eq.rec Int a (fun x _ => (cdeg A x).carrier) z b h).1 = tr A h z.1 := by subst h; rfl
theorem crec2 (A : ZDGA) {a b : Int} (h : a = b) (z : (cdeg A a).carrier) :
    (@Eq.rec Int a (fun x _ => (cdeg A x).carrier) z b h).2 = tr A (congrArg (· + 1) h) z.2 := by subst h; rfl

theorem cdeg_ext (A : ZDGA) (n : Int) (a b : (cdeg A n).carrier) (h1 : a.1 = b.1) (h2 : a.2 = b.2) : a = b :=
  Prod.ext h1 h2

section CONE
variable (A : ZDGA) (p : Nat)
theorem cn_d_add : ∀ n (x y : (cdeg A n).carrier), cd A p n (x + y) = cd A p n x + cd A p n y := by
  intro n x y
  apply cdeg_ext <;> try simp only [cadd1, cadd2, czs1, czs2, czero1, czero2]
  · simp only [cd, cdadd, ag_add, ag_zsmul, ag_nsmul, cadd1, cadd2, d_add', smul_add]; abel
  · simp only [cd, cdadd, ag_add, cadd2, d_add']
theorem cn_d_sq : ∀ n x, cd A p (n + 1) (cd A p n x) = (0 : (cdeg A ((n + 1) + 1)).carrier) := by
  intro n x
  apply cdeg_ext <;> try simp only [cadd1, cadd2, czs1, czs2, czero1, czero2]
  · simp only [cd, cdzero, ag_add, ag_zsmul, ag_nsmul, d_add', d_zsmul', d_nsmul', dd, sI_succ (n + 1), neg_smul]
    abel
  · simp [cd]
theorem cn_d_one : cd A p 0 ((A.one, 0) : (cdeg A 0).carrier) = (0 : (cdeg A 1).carrier) := by
  apply cdeg_ext <;> try simp only [cadd1, cadd2, czs1, czs2, czero1, czero2]
  · simp [cd, A.d_one]
  · simp [cd]
theorem cn_mal : ∀ m n x (y z : (cdeg A n).carrier), cmul A m n x (y + z) = cmul A m n x y + cmul A m n x z := by
  intro m n x y z
  apply cdeg_ext <;> try simp only [cadd1, cadd2, czs1, czs2, czero1, czero2]
  · simp [cmul]
  · simp only [cmul, cdadd, ag_add, ag_zsmul, cadd1, cadd2, mul_addL, mul_addR, tr_add, smul_add]; abel
theorem cn_mar : ∀ m n (x y : (cdeg A m).carrier) z, cmul A m n (x + y) z = cmul A m n x z + cmul A m n y z := by
  intro m n x y z
  apply cdeg_ext <;> try simp only [cadd1, cadd2, czs1, czs2, czero1, czero2]
  · simp [cmul]
  · simp only [cmul, cdadd, ag_add, ag_zsmul, cadd1, cadd2, mul_addL, mul_addR, tr_add, smul_add]; abel
theorem cn_assoc : ∀ m n k x y z, @Eq.rec Int ((m + n) + k) (fun x _ => (cdeg A x).carrier)
    (cmul A (m + n) k (cmul A m n x y) z) (m + (n + k)) (Int.add_assoc m n k) = cmul A m (n + k) x (cmul A n k y z) := by
  intro m n k x y z
  rw [crec]
  apply cdeg_ext <;> try simp only [cadd1, cadd2, czs1, czs2, czero1, czero2]
  · exact A.mul_assoc m n k x.1 y.1 z.1
  · simp only [cmul, ag_add, ag_zsmul, mul_addL, mul_addR, tr_add, smul_add, mul_zsmul', zsmul_mul', tr_zsmul,
      mul_trL, mul_trR, tr_tr, assoc', sI_add]
    rcases sI_cases n with hn | hn <;> rcases sI_cases k with hk | hk <;> simp [hn, hk, neg_smul] <;> abel
theorem cn_one_mul : ∀ n x, @Eq.rec Int (0 + n) (fun x _ => (cdeg A x).carrier)
    (cmul A 0 n ((A.one, 0) : (cdeg A 0).carrier) x) n (Int.zero_add n) = x := by
  intro n x
  rw [crec]
  apply cdeg_ext <;> try simp only [cadd1, cadd2, czs1, czs2, czero1, czero2]
  · exact A.one_mul n x.1
  · simp [cmul, one_mul'']
theorem cn_mul_one : ∀ n x, @Eq.rec Int (n + 0) (fun x _ => (cdeg A x).carrier)
    (cmul A n 0 x ((A.one, 0) : (cdeg A 0).carrier)) n (Int.add_zero n) = x := by
  intro n x
  rw [crec]
  apply cdeg_ext <;> try simp only [cadd1, cadd2, czs1, czs2, czero1, czero2]
  · exact A.mul_one n x.1
  · simp [cmul, mul_one'']
theorem cn_d_mul : ∀ m n x y, cd A p (m + n) (cmul A m n x y) =
    (@Eq.rec Int ((m + 1) + n) (fun x _ => (cdeg A x).carrier) (cmul A (m + 1) n (cd A p m x) y) ((m + n) + 1) (by omega))
    + (signInt m) •
      (@Eq.rec Int (m + (n + 1)) (fun x _ => (cdeg A x).carrier) (cmul A m (n + 1) x (cd A p n y)) ((m + n) + 1)
        (Int.add_assoc m n 1).symm) := by
  intro m n x y
  apply cdeg_ext <;> simp only [cadd1, cadd2, czs1, czs2, crec1, crec2]
  · simp only [cd, cmul, cdadd, ag_add, ag_zsmul, ag_nsmul, cadd1, czs1, mul_addL, mul_addR, tr_add, smul_add,
      mul_zsmul', zsmul_mul', mul_nsmul', nsmul_mul', tr_zsmul, tr_nsmul, mul_trL, mul_trR, tr_tr, d_add', d_tr,
      d_zsmul', d_nsmul', dmul', sI_add, sI_succ, sI_one]
    rcases sI_cases m with hm | hm <;> rcases sI_cases n with hn | hn <;> simp [hm, hn, neg_smul] <;> abel
  · simp only [cd, cmul, cdadd, ag_add, ag_zsmul, ag_nsmul, cadd2, czs2, mul_addL, mul_addR, tr_add, smul_add,
      mul_zsmul', zsmul_mul', mul_nsmul', nsmul_mul', tr_zsmul, tr_nsmul, mul_trL, mul_trR, tr_tr, d_add', d_tr,
      d_zsmul', d_nsmul', dmul', sI_add, sI_succ, dd, sI_one]
    rcases sI_cases m with hm | hm <;> rcases sI_cases n with hn | hn <;> simp [hm, hn, neg_smul] <;> abel
end CONE

def cone (A : ZDGA) (p : Nat) : ZDGA where
  deg := cdeg A
  d := cd A p
  d_add := cn_d_add A p
  d_sq := cn_d_sq A p
  one := (A.one, 0)
  mul := cmul A
  d_one := cn_d_one A p
  mul_add_left := cn_mal A
  mul_add_right := cn_mar A
  mul_assoc := cn_assoc A
  one_mul := cn_one_mul A
  mul_one := cn_mul_one A
  d_mul := cn_d_mul A p

theorem cone_kos (A : ZDGA) (p : Nat) : IsModPKoszul p A (cone A p) :=
  ⟨fun _ z => z, fun _ _ _ h => h, fun _ p0 => ⟨p0, rfl⟩, rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ => rfl⟩

end OMA.P_mo_387484

namespace OMA.P_mo_387484

section COH
variable (M : ZDGA)

theorem rel_equiv (n : Int) : Equivalence (CohomRel M n) := by
  refine ⟨fun x => ⟨0, ?_⟩, fun {x y} h => ?_, fun {x y w} h1 h2 => ?_⟩
  · simp
  · obtain ⟨z, hz⟩ := h
    refine ⟨-z, ?_⟩
    simp only [ag_add, ag_neg, rec_tr, d_neg', tr_neg] at hz ⊢
    rw [← hz]; abel
  · obtain ⟨z1, hz1⟩ := h1
    obtain ⟨z2, hz2⟩ := h2
    refine ⟨z1 + z2, ?_⟩
    simp only [ag_add, ag_neg, rec_tr, d_add', tr_add] at hz1 hz2 ⊢
    rw [← hz1, ← hz2]; abel

theorem cl_eq {n : Int} {x y : Cocycle M n} : Quot.mk (CohomRel M n) x = Quot.mk _ y ↔ CohomRel M n x y :=
  ⟨fun h => (rel_equiv M n).eqvGen_iff.mp (Quot.eqvGen_exact h), Quot.sound⟩

theorem rel0 (x y : Cocycle M 0) :
    CohomRel M 0 x y ↔ ∃ z : (M.deg (-1)).carrier, x.val - y.val = M.d (-1) z := Iff.rfl
theorem rel1 (x y : Cocycle M 1) :
    CohomRel M 1 x y ↔ ∃ z : (M.deg 0).carrier, x.val - y.val = M.d 0 z := Iff.rfl

theorem mk_congr {n : Int} {v v' : (M.deg n).carrier} (h : v = v') (hv : M.d n v = 0) (hv' : M.d n v' = 0) :
    Quot.mk (CohomRel M n) ⟨v, hv⟩ = Quot.mk (CohomRel M n) ⟨v', hv'⟩ := by subst h; rfl

def m10 (z : (M.deg (-1)).carrier) (y : (M.deg 0).carrier) : (M.deg (-1)).carrier := M.mul (-1) 0 z y
def m01 (x : (M.deg 0).carrier) (w : (M.deg (-1)).carrier) : (M.deg (-1)).carrier := M.mul 0 (-1) x w
def m00 (x y : (M.deg 0).carrier) : (M.deg 0).carrier := M.mul 0 0 x y

theorem dm10 (z : (M.deg (-1)).carrier) (y : (M.deg 0).carrier) (hy : M.d 0 y = 0) :
    M.d (-1) (m10 M z y) = m00 M (M.d (-1) z) y := by
  have h := dmul' M (-1) 0 z y
  rw [hy] at h
  simp only [mul_zero', tr_zero, smul_zero, add_zero] at h
  exact h
theorem dm01 (x : (M.deg 0).carrier) (w : (M.deg (-1)).carrier) (hx : M.d 0 x = 0) :
    M.d (-1) (m01 M x w) = m00 M x (M.d (-1) w) := by
  have h := dmul' M 0 (-1) x w
  rw [hx] at h
  simp only [zero_mul', tr_zero, sI_zero, one_smul, zero_add] at h
  exact h

theorem m00_subR (x x' y : (M.deg 0).carrier) : m00 M (x - x') y = m00 M x y - m00 M x' y :=
  map_sub (mulRH M 0 0 y) x x'
theorem m00_subL (x y y' : (M.deg 0).carrier) : m00 M x (y - y') = m00 M x y - m00 M x y' :=
  map_sub (mulLH M 0 0 x) y y'

theorem relmul (x x' y y' : (M.deg 0).carrier) (hx' : M.d 0 x' = 0) (hy : M.d 0 y = 0)
    (z w : (M.deg (-1)).carrier) (hz : x - x' = M.d (-1) z) (hw : y - y' = M.d (-1) w) :
    m00 M x y - m00 M x' y' = M.d (-1) (m10 M z y + m01 M x' w) := by
  rw [d_add', dm10 M z y hy, dm01 M x' w hx', ← hz, ← hw, m00_subR, m00_subL]
  abel

def Cl0 (x : (M.deg 0).carrier) (h : M.d 0 x = 0) : Cohom M 0 := Quot.mk _ ⟨x, h⟩

theorem cl0_eq {x y : (M.deg 0).carrier} (hx : M.d 0 x = 0) (hy : M.d 0 y = 0) :
    Cl0 M x hx = Cl0 M y hy ↔ ∃ z : (M.deg (-1)).carrier, x - y = M.d (-1) z :=
  (cl_eq M).trans (rel0 M ⟨x, hx⟩ ⟨y, hy⟩)

end COH

theorem dcoc_add (M : ZDGA) {x y : (M.deg 0).carrier} (hx : M.d 0 x = 0) (hy : M.d 0 y = 0) :
    M.d 0 (x + y) = 0 := by rw [d_add', hx, hy, add_zero]
theorem dcoc_mul (M : ZDGA) {x y : (M.deg 0).carrier} (hx : M.d 0 x = 0) (hy : M.d 0 y = 0) :
    M.d 0 (m00 M x y) = 0 := by
  have h := dmul' M 0 0 x y
  rw [hx, hy] at h
  simp only [zero_mul', mul_zero', tr_zero, smul_zero, add_zero] at h
  exact h

-- unpacked ring structure on H^0
theorem c0r_unpack (M : ZDGA) (R : RingObj) (h : IsCohom0Ring M R) :
    ∃ g : Cohom M 0 → R.carrier, (∀ x y, g x = g y → x = y) ∧ (∀ y, ∃ x, g x = y) ∧
      g (Cl0 M M.one M.d_one) = R.one ∧
      (∀ x y (hx : M.d 0 x = 0) (hy : M.d 0 y = 0), g (Cl0 M (x + y) (dcoc_add M hx hy)) =
        R.add (g (Cl0 M x hx)) (g (Cl0 M y hy))) ∧
      (∀ x y (hx : M.d 0 x = 0) (hy : M.d 0 y = 0), g (Cl0 M (m00 M x y) (dcoc_mul M hx hy)) =
        R.mul (g (Cl0 M x hx)) (g (Cl0 M y hy))) := by
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := h
  exact ⟨g, h1, h2, h3, fun x y hx hy => h4 ⟨x, hx⟩ ⟨y, hy⟩, fun x y hx hy => h5 ⟨x, hx⟩ ⟨y, hy⟩⟩

theorem c0r_pack (M : ZDGA) (R : RingObj) (g : Cohom M 0 → R.carrier) (h1 : ∀ x y, g x = g y → x = y)
    (h2 : ∀ y, ∃ x, g x = y) (h3 : g (Cl0 M M.one M.d_one) = R.one)
    (h4 : ∀ x y (hx : M.d 0 x = 0) (hy : M.d 0 y = 0), g (Cl0 M (x + y) (dcoc_add M hx hy)) =
        R.add (g (Cl0 M x hx)) (g (Cl0 M y hy)))
    (h5 : ∀ x y (hx : M.d 0 x = 0) (hy : M.d 0 y = 0), g (Cl0 M (m00 M x y) (dcoc_mul M hx hy)) =
        R.mul (g (Cl0 M x hx)) (g (Cl0 M y hy))) : IsCohom0Ring M R :=
  ⟨g, h1, h2, h3, fun a b => h4 a.1 b.1 a.2 b.2, fun a b => h5 a.1 b.1 a.2 b.2⟩

theorem cl0_ind (M : ZDGA) {P : Cohom M 0 → Prop} (h : ∀ x (hx : M.d 0 x = 0), P (Cl0 M x hx)) : ∀ q, P q := by
  intro q
  induction q using Quot.ind with
  | mk a => exact h a.1 a.2

theorem iso2 (M : ZDGA) (R S : RingObj) (hR : IsCohom0Ring M R) (hS : IsCohom0Ring M S) : RingIso R S := by
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := c0r_unpack M R hR
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := c0r_unpack M S hS
  choose ψ hψ using g2
  have hψg : ∀ q, ψ (g q) = q := fun q => g1 _ _ (hψ _)
  have rep : ∀ r, ∃ x, ∃ hx : M.d 0 x = 0, ψ r = Cl0 M x hx := by
    intro r
    obtain ⟨⟨x, hx⟩, e⟩ := Quot.exists_rep (ψ r)
    exact ⟨x, hx, e.symm⟩
  refine ⟨fun r => h (ψ r), ?_, ?_, ?_, ?_, ?_⟩
  · show h (ψ R.one) = S.one
    rw [← g3, hψg, h3]
  · intro r s
    obtain ⟨x, hx, ex⟩ := rep r
    obtain ⟨y, hy, ey⟩ := rep s
    have : ψ (R.add r s) = Cl0 M (x + y) (dcoc_add M hx hy) := by
      apply g1; rw [hψ, g4 x y hx hy, ← ex, ← ey, hψ, hψ]
    show h (ψ (R.add r s)) = S.add (h (ψ r)) (h (ψ s))
    rw [this, h4 x y hx hy, ex, ey]
  · intro r s
    obtain ⟨x, hx, ex⟩ := rep r
    obtain ⟨y, hy, ey⟩ := rep s
    have : ψ (R.mul r s) = Cl0 M (m00 M x y) (dcoc_mul M hx hy) := by
      apply g1; rw [hψ, g5 x y hx hy, ← ex, ← ey, hψ, hψ]
    show h (ψ (R.mul r s)) = S.mul (h (ψ r)) (h (ψ s))
    rw [this, h5 x y hx hy, ex, ey]
  · intro r s e
    have := h1 _ _ e
    rw [← hψ r, ← hψ s, this]
  · intro s
    obtain ⟨q, hq⟩ := h2 s
    exact ⟨g q, by show h (ψ (g q)) = s; rw [hψg, hq]⟩

theorem transport (MA MB : ZDGA) (φ : (MA.deg 0).carrier → (MB.deg 0).carrier)
    (hcoc : ∀ z, MA.d 0 z = 0 → MB.d 0 (φ z) = 0)
    (hone : φ MA.one = MB.one) (hadd : ∀ a b, φ (a + b) = φ a + φ b)
    (hmul : ∀ a b, φ (m00 MA a b) = m00 MB (φ a) (φ b))
    (hrel : ∀ a b (ha : MA.d 0 a = 0) (hb : MA.d 0 b = 0), Cl0 MA a ha = Cl0 MA b hb →
      Cl0 MB (φ a) (hcoc a ha) = Cl0 MB (φ b) (hcoc b hb))
    (hinj : ∀ a b (ha : MA.d 0 a = 0) (hb : MA.d 0 b = 0),
      Cl0 MB (φ a) (hcoc a ha) = Cl0 MB (φ b) (hcoc b hb) → Cl0 MA a ha = Cl0 MA b hb)
    (hsurj : ∀ b (hb : MB.d 0 b = 0), ∃ a, ∃ ha : MA.d 0 a = 0, Cl0 MB (φ a) (hcoc a ha) = Cl0 MB b hb)
    (R : RingObj) : IsCohom0Ring MA R ↔ IsCohom0Ring MB R := by
  let Φ : Cohom MA 0 → Cohom MB 0 :=
    Quot.lift (fun a => Cl0 MB (φ a.1) (hcoc a.1 a.2)) (fun a b hab => hrel a.1 b.1 a.2 b.2 (Quot.sound hab))
  have hΦ : ∀ a ha, Φ (Cl0 MA a ha) = Cl0 MB (φ a) (hcoc a ha) := fun _ _ => rfl
  have Φinj : ∀ x y, Φ x = Φ y → x = y := by
    intro x y
    induction x using cl0_ind with
    | h a ha =>
    induction y using cl0_ind with
    | h b hb => rw [hΦ, hΦ]; exact hinj a b ha hb
  have Φsurj : ∀ y, ∃ x, Φ x = y := by
    intro y
    induction y using cl0_ind with
    | h b hb => obtain ⟨a, ha, e⟩ := hsurj b hb; exact ⟨Cl0 MA a ha, e⟩
  have oneE : Φ (Cl0 MA MA.one MA.d_one) = Cl0 MB MB.one MB.d_one := by
    rw [hΦ]; exact mk_congr MB hone _ _
  have addE : ∀ a b ha hb, Φ (Cl0 MA (a + b) (dcoc_add MA ha hb)) =
      Cl0 MB (φ a + φ b) (dcoc_add MB (hcoc a ha) (hcoc b hb)) := by
    intro a b ha hb; rw [hΦ]; exact mk_congr MB (hadd a b) _ _
  have mulE : ∀ a b ha hb, Φ (Cl0 MA (m00 MA a b) (dcoc_mul MA ha hb)) =
      Cl0 MB (m00 MB (φ a) (φ b)) (dcoc_mul MB (hcoc a ha) (hcoc b hb)) := by
    intro a b ha hb; rw [hΦ]; exact mk_congr MB (hmul a b) _ _
  constructor
  · intro hR
    obtain ⟨g, g1, g2, g3, g4, g5⟩ := c0r_unpack MA R hR
    choose ψ hψ using Φsurj
    have hψΦ : ∀ q, ψ (Φ q) = q := fun q => Φinj _ _ (hψ _)
    have rep : ∀ q, ∃ x, ∃ hx : MA.d 0 x = 0, ψ q = Cl0 MA x hx := by
      intro q
      obtain ⟨⟨x, hx⟩, e⟩ := Quot.exists_rep (ψ q)
      exact ⟨x, hx, e.symm⟩
    refine c0r_pack MB R (fun q => g (ψ q)) ?_ ?_ ?_ ?_ ?_
    · intro x y e
      rw [← hψ x, ← hψ y, g1 _ _ e]
    · intro r
      obtain ⟨q, hq⟩ := g2 r
      exact ⟨Φ q, by show g (ψ (Φ q)) = r; rw [hψΦ, hq]⟩
    · show g (ψ _) = R.one
      rw [← oneE, hψΦ, g3]
    · intro x y hx hy
      obtain ⟨a, ha, ea⟩ := rep (Cl0 MB x hx)
      obtain ⟨b, hb, eb⟩ := rep (Cl0 MB y hy)
      have ra : Cl0 MB (φ a) (hcoc a ha) = Cl0 MB x hx := by rw [← hΦ a ha, ← ea, hψ]
      have rb : Cl0 MB (φ b) (hcoc b hb) = Cl0 MB y hy := by rw [← hΦ b hb, ← eb, hψ]
      have : ψ (Cl0 MB (x + y) (dcoc_add MB hx hy)) = Cl0 MA (a + b) (dcoc_add MA ha hb) := by
        apply Φinj
        rw [hψ, addE a b ha hb]
        obtain ⟨z1, hz1⟩ := (cl0_eq MB _ _).mp ra
        obtain ⟨z2, hz2⟩ := (cl0_eq MB _ _).mp rb
        refine ((cl0_eq MB _ _).mpr ⟨z1 + z2, ?_⟩).symm
        rw [d_add', ← hz1, ← hz2]; abel
      show g (ψ _) = R.add (g (ψ _)) (g (ψ _))
      rw [this, g4 a b ha hb, ea, eb]
    · intro x y hx hy
      obtain ⟨a, ha, ea⟩ := rep (Cl0 MB x hx)
      obtain ⟨b, hb, eb⟩ := rep (Cl0 MB y hy)
      have ra : Cl0 MB (φ a) (hcoc a ha) = Cl0 MB x hx := by rw [← hΦ a ha, ← ea, hψ]
      have rb : Cl0 MB (φ b) (hcoc b hb) = Cl0 MB y hy := by rw [← hΦ b hb, ← eb, hψ]
      have : ψ (Cl0 MB (m00 MB x y) (dcoc_mul MB hx hy)) = Cl0 MA (m00 MA a b) (dcoc_mul MA ha hb) := by
        apply Φinj
        rw [hψ, mulE a b ha hb]
        obtain ⟨z1, hz1⟩ := (cl0_eq MB _ _).mp ra
        obtain ⟨z2, hz2⟩ := (cl0_eq MB _ _).mp rb
        exact ((cl0_eq MB _ _).mpr ⟨_, relmul MB _ _ _ _ hx (hcoc b hb) z1 z2 hz1 hz2⟩).symm
      show g (ψ _) = R.mul (g (ψ _)) (g (ψ _))
      rw [this, g5 a b ha hb, ea, eb]
  · intro hR
    obtain ⟨g, g1, g2, g3, g4, g5⟩ := c0r_unpack MB R hR
    refine c0r_pack MA R (fun q => g (Φ q)) ?_ ?_ ?_ ?_ ?_
    · intro x y e; exact Φinj _ _ (g1 _ _ e)
    · intro r
      obtain ⟨q, hq⟩ := g2 r
      obtain ⟨x, hx⟩ := Φsurj q
      exact ⟨x, by show g (Φ x) = r; rw [hx, hq]⟩
    · rw [oneE, g3]
    · intro x y hx hy
      rw [addE x y hx hy, g4 _ _ (hcoc x hx) (hcoc y hy), hΦ, hΦ]
    · intro x y hx hy
      rw [mulE x y hx hy, g5 _ _ (hcoc x hx) (hcoc y hy), hΦ, hΦ]

end OMA.P_mo_387484

namespace OMA.P_mo_387484

section W
variable (A : ZDGA)
def dAm (y : (A.deg (-1)).carrier) : (A.deg 0).carrier := A.d (-1) y
def dA0 (x : (A.deg 0).carrier) : (A.deg 1).carrier := A.d 0 x
def dA1 (u : (A.deg 1).carrier) : (A.deg 2).carrier := A.d 1 u
def mu01 (x : (A.deg 0).carrier) (u : (A.deg 1).carrier) : (A.deg 1).carrier := A.mul 0 1 x u
def mu10 (u : (A.deg 1).carrier) (x : (A.deg 0).carrier) : (A.deg 1).carrier := A.mul 1 0 u x
def dAmH : (A.deg (-1)).carrier →+ (A.deg 0).carrier := dH A (-1)
def dA0H : (A.deg 0).carrier →+ (A.deg 1).carrier := dH A 0
def dA1H : (A.deg 1).carrier →+ (A.deg 2).carrier := dH A 1
theorem dAm_add (x y) : dAm A (x + y) = dAm A x + dAm A y := map_add (dAmH A) x y
theorem dAm_sub (x y) : dAm A (x - y) = dAm A x - dAm A y := map_sub (dAmH A) x y
theorem dAm_neg (x) : dAm A (-x) = - dAm A x := map_neg (dAmH A) x
theorem dAm_nsmul (k : Nat) (x) : dAm A (k • x) = k • dAm A x := map_nsmul (dAmH A) k x
theorem dA0_add (x y) : dA0 A (x + y) = dA0 A x + dA0 A y := map_add (dA0H A) x y
theorem dA0_sub (x y) : dA0 A (x - y) = dA0 A x - dA0 A y := map_sub (dA0H A) x y
theorem dA0_nsmul (k : Nat) (x) : dA0 A (k • x) = k • dA0 A x := map_nsmul (dA0H A) k x
theorem dA0_zero : dA0 A 0 = 0 := map_zero (dA0H A)
theorem dA1_add (x y) : dA1 A (x + y) = dA1 A x + dA1 A y := map_add (dA1H A) x y
theorem dA1_sub (x y) : dA1 A (x - y) = dA1 A x - dA1 A y := map_sub (dA1H A) x y
theorem dA1_nsmul (k : Nat) (x) : dA1 A (k • x) = k • dA1 A x := map_nsmul (dA1H A) k x
theorem dA1_zero : dA1 A 0 = 0 := map_zero (dA1H A)
theorem dA0_dAm (y) : dA0 A (dAm A y) = 0 := A.d_sq (-1) y
theorem dA1_dA0 (x) : dA1 A (dA0 A x) = 0 := A.d_sq 0 x
end W

section FW
variable {A B : ZDGA} (f : ZDGAHom A B)
def fH (n : Int) : (A.deg n).carrier →+ (B.deg n).carrier := AddMonoidHom.mk' (f.toFun n) (f.map_add n)
theorem f_add (n : Int) (x y : (A.deg n).carrier) : f.toFun n (x + y) = f.toFun n x + f.toFun n y := f.map_add n x y
theorem f_zero (n : Int) : f.toFun n 0 = 0 := map_zero (fH f n)
theorem f_sub (n : Int) (x y : (A.deg n).carrier) : f.toFun n (x - y) = f.toFun n x - f.toFun n y := map_sub (fH f n) x y
theorem f_nsmul (n : Int) (k : Nat) (x : (A.deg n).carrier) : f.toFun n (k • x) = k • f.toFun n x := map_nsmul (fH f n) k x
theorem f_zsmul (n : Int) (k : Int) (x : (A.deg n).carrier) : f.toFun n (k • x) = k • f.toFun n x := map_zsmul (fH f n) k x
theorem f_tr {a b : Int} (h : a = b) (x : (A.deg a).carrier) : f.toFun b (tr A h x) = tr B h (f.toFun a x) := by
  subst h; rfl
theorem fdm (y : (A.deg (-1)).carrier) : f.toFun 0 (dAm A y) = dAm B (f.toFun (-1) y) := f.map_d (-1) y
theorem fd0 (x : (A.deg 0).carrier) : f.toFun 1 (dA0 A x) = dA0 B (f.toFun 0 x) := f.map_d 0 x
theorem fd1 (u : (A.deg 1).carrier) : f.toFun 2 (dA1 A u) = dA1 B (f.toFun 1 u) := f.map_d 1 u
end FW

structure KD (p : Nat) (A M : ZDGA) where
  e : ∀ n : Int, (M.deg n).carrier → (A.deg n).carrier × (A.deg (n + 1)).carrier
  inj : ∀ n x y, e n x = e n y → x = y
  surj : ∀ n q, ∃ x, e n x = q
  one : e 0 M.one = (A.one, 0)
  add : ∀ n x y, e n (x + y) = e n x + e n y
  d : ∀ n x, e (n + 1) (M.d n x) =
    (A.d n (e n x).1 + signInt (n + 1) • p • (e n x).2, A.d (n + 1) (e n x).2)
  mul : ∀ m n x y, e (m + n) (M.mul m n x y) = (A.mul m n (e m x).1 (e n y).1,
      tr A (Int.add_assoc m n 1).symm (A.mul m (n + 1) (e m x).1 (e n y).2) +
      signInt n • tr A (by omega) (A.mul (m + 1) n (e m x).2 (e n y).1))

noncomputable def KD.of {p : Nat} {A M : ZDGA} (h : IsModPKoszul p A M) : KD p A M where
  e := Classical.choose h
  inj := (Classical.choose_spec h).1
  surj := (Classical.choose_spec h).2.1
  one := (Classical.choose_spec h).2.2.1
  add := (Classical.choose_spec h).2.2.2.1
  d := (Classical.choose_spec h).2.2.2.2.1
  mul := (Classical.choose_spec h).2.2.2.2.2

namespace KD
variable {p : Nat} {A M : ZDGA} (K : KD p A M)
def hom (n : Int) : (M.deg n).carrier →+ (A.deg n).carrier × (A.deg (n + 1)).carrier :=
  AddMonoidHom.mk' (K.e n) (K.add n)
theorem e_zero (n : Int) : K.e n 0 = 0 := map_zero (K.hom n)
theorem e_sub (n : Int) (x y : (M.deg n).carrier) : K.e n (x - y) = K.e n x - K.e n y := map_sub (K.hom n) x y
def x (z : (M.deg 0).carrier) : (A.deg 0).carrier := (K.e 0 z).1
def u (z : (M.deg 0).carrier) : (A.deg 1).carrier := (K.e 0 z).2
theorem x_add (a b) : K.x (a + b) = K.x a + K.x b := by unfold x; rw [K.add]; rfl
theorem u_add (a b) : K.u (a + b) = K.u a + K.u b := by unfold u; rw [K.add]; rfl
theorem x_sub (a b) : K.x (a - b) = K.x a - K.x b := by unfold x; rw [K.e_sub]; rfl
theorem u_sub (a b) : K.u (a - b) = K.u a - K.u b := by unfold u; rw [K.e_sub]; rfl
theorem x_one : K.x M.one = A.one := by unfold x; rw [K.one]
theorem u_one : K.u M.one = 0 := by unfold u; rw [K.one]
theorem ext' {a b : (M.deg 0).carrier} (h1 : K.x a = K.x b) (h2 : K.u a = K.u b) : a = b :=
  K.inj 0 a b (Prod.ext h1 h2)
theorem mk' (x0 : (A.deg 0).carrier) (u0 : (A.deg 1).carrier) : ∃ z, K.x z = x0 ∧ K.u z = u0 := by
  obtain ⟨z, hz⟩ := K.surj 0 (x0, u0)
  exact ⟨z, by unfold x; rw [hz], by unfold u; rw [hz]⟩
theorem x_mul (a b) : K.x (m00 M a b) = m00 A (K.x a) (K.x b) := by
  have h := K.mul 0 0 a b
  exact congrArg Prod.fst h
theorem u_mul (a b) : K.u (m00 M a b) = mu01 A (K.x a) (K.u b) + mu10 A (K.u a) (K.x b) := by
  have h := congrArg Prod.snd (K.mul 0 0 a b)
  simp only [sI_zero, one_smul] at h
  exact h
theorem cocyc (z : (M.deg 0).carrier) : M.d 0 z = 0 ↔ (dA0 A (K.x z) = p • K.u z ∧ dA1 A (K.u z) = 0) := by
  have hd := K.d 0 z
  have s1 : signInt (0 + 1) = -1 := rfl
  rw [s1, neg_smul, one_smul] at hd
  constructor
  · intro h
    rw [h, K.e_zero] at hd
    have h1 := congrArg Prod.fst hd
    have h2 := congrArg Prod.snd hd
    exact ⟨add_neg_eq_zero.mp h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩
    apply K.inj (0 + 1)
    rw [hd, K.e_zero]
    exact Prod.ext (add_neg_eq_zero.mpr h1) h2
theorem rel (z1 z2 : (M.deg 0).carrier) : (∃ t : (M.deg (-1)).carrier, z1 - z2 = M.d (-1) t) ↔
    ∃ (y : (A.deg (-1)).carrier) (w : (A.deg 0).carrier),
      K.x z1 - K.x z2 = dAm A y + p • w ∧ K.u z1 - K.u z2 = dA0 A w := by
  constructor
  · rintro ⟨t, ht⟩
    have hd := K.d (-1) t
    have h0 : K.e 0 (z1 - z2) = K.e 0 (M.d (-1) t) := by rw [ht]
    rw [K.e_sub] at h0
    have h3 := h0.trans hd
    refine ⟨(K.e (-1) t).1, (K.e (-1) t).2, ?_, ?_⟩
    · have := congrArg Prod.fst h3
      simp only [Prod.fst_sub] at this
      rw [show signInt (-1 + 1) = 1 from rfl, one_smul] at this
      exact this
    · have := congrArg Prod.snd h3
      simp only [Prod.snd_sub] at this
      exact this
  · rintro ⟨y, w, h1, h2⟩
    obtain ⟨t, ht⟩ := K.surj (-1) (y, w)
    refine ⟨t, K.inj 0 _ _ ?_⟩
    have hd := K.d (-1) t
    rw [ht, show signInt (-1 + 1) = 1 from rfl, one_smul] at hd
    rw [K.e_sub]
    refine (Prod.ext ?_ ?_).trans hd.symm
    · exact h1
    · exact h2
end KD

section QI
variable {A B : ZDGA} (f : ZDGAHom A B)

def Cl1 (M : ZDGA) (u : (M.deg 1).carrier) (h : M.d 1 u = 0) : Cohom M 1 := Quot.mk _ ⟨u, h⟩

theorem cl1_eq (M : ZDGA) {x y : (M.deg 1).carrier} (hx : M.d 1 x = 0) (hy : M.d 1 y = 0) :
    Cl1 M x hx = Cl1 M y hy ↔ ∃ z : (M.deg 0).carrier, x - y = M.d 0 z :=
  (cl_eq M).trans (rel1 M ⟨x, hx⟩ ⟨y, hy⟩)

theorem qi_i0 (hf : IsQuasiIso f) (x : (A.deg 0).carrier) (hx : A.d 0 x = 0) (t : (B.deg (-1)).carrier)
    (ht : f.toFun 0 x = dAm B t) : ∃ g : (A.deg (-1)).carrier, x = dAm A g := by
  have e : mapCohom f 0 (Cl0 A x hx) = mapCohom f 0 (Cl0 A 0 (d_zero' A 0)) := by
    show Cl0 B (f.toFun 0 x) _ = Cl0 B (f.toFun 0 0) _
    refine (cl0_eq B _ _).mpr ⟨t, ?_⟩
    rw [f_zero, sub_zero, ht]; rfl
  obtain ⟨g, hg⟩ := (cl0_eq A _ _).mp ((hf 0).1 _ _ e)
  exact ⟨g, by rw [← sub_zero x]; exact hg⟩

theorem qi_s0 (hf : IsQuasiIso f) (y : (B.deg 0).carrier) (hy : B.d 0 y = 0) :
    ∃ x, ∃ hx : A.d 0 x = 0, ∃ t : (B.deg (-1)).carrier, f.toFun 0 x - y = dAm B t := by
  obtain ⟨q, hq⟩ := (hf 0).2 (Cl0 B y hy)
  obtain ⟨⟨x, hx⟩, rfl⟩ := Quot.exists_rep q
  have hq' : Cl0 B (f.toFun 0 x) (by rw [← f.map_d, hx]; exact f_zero f _) = Cl0 B y hy := hq
  obtain ⟨t, ht⟩ := (cl0_eq B _ _).mp hq'
  exact ⟨x, hx, t, ht⟩

theorem qi_i1 (hf : IsQuasiIso f) (u : (A.deg 1).carrier) (hu : A.d 1 u = 0) (w : (B.deg 0).carrier)
    (hw : f.toFun 1 u = dA0 B w) : ∃ a : (A.deg 0).carrier, u = dA0 A a := by
  have e : mapCohom f 1 (Cl1 A u hu) = mapCohom f 1 (Cl1 A 0 (d_zero' A 1)) := by
    show Cl1 B (f.toFun 1 u) _ = Cl1 B (f.toFun 1 0) _
    refine (cl1_eq B _ _).mpr ⟨w, ?_⟩
    rw [f_zero, sub_zero, hw]; rfl
  obtain ⟨g, hg⟩ := (cl1_eq A _ _).mp ((hf 1).1 _ _ e)
  exact ⟨g, by rw [← sub_zero u]; exact hg⟩

theorem qi_s1 (hf : IsQuasiIso f) (v : (B.deg 1).carrier) (hv : B.d 1 v = 0) :
    ∃ u, ∃ hu : A.d 1 u = 0, ∃ w : (B.deg 0).carrier, f.toFun 1 u - v = dA0 B w := by
  obtain ⟨q, hq⟩ := (hf 1).2 (Cl1 B v hv)
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep q
  have hq' : Cl1 B (f.toFun 1 u) (by rw [← f.map_d, hu]; exact f_zero f _) = Cl1 B v hv := hq
  obtain ⟨w, hw⟩ := (cl1_eq B _ _).mp hq'
  exact ⟨u, hu, w, hw⟩

theorem chase_inj (hf : IsQuasiIso f) (p : Nat) (x : (A.deg 0).carrier) (u : (A.deg 1).carrier)
    (hx : dA0 A x = p • u) (hu : dA1 A u = 0) (yB : (B.deg (-1)).carrier) (wB : (B.deg 0).carrier)
    (h1 : f.toFun 0 x = dAm B yB + p • wB) (h2 : f.toFun 1 u = dA0 B wB) :
    ∃ (g : (A.deg (-1)).carrier) (w : (A.deg 0).carrier), x = dAm A g + p • w ∧ u = dA0 A w := by
  obtain ⟨a, ha⟩ := qi_i1 f hf u hu wB h2
  have hw' : B.d 0 (wB - f.toFun 0 a) = 0 := by
    show dA0 B (wB - f.toFun 0 a) = 0
    rw [dA0_sub, ← fd0, ← ha, h2, sub_self]
  obtain ⟨c, hc, t, ht⟩ := qi_s0 f hf _ hw'
  have hx' : A.d 0 (x - p • a - p • c) = 0 := by
    show dA0 A (x - p • a - p • c) = 0
    have hc' : dA0 A c = 0 := hc
    rw [dA0_sub, dA0_sub, dA0_nsmul, dA0_nsmul, hx, ← ha, hc', smul_zero, sub_self, sub_zero]
  have hf' : f.toFun 0 (x - p • a - p • c) = dAm B (yB - p • t) := by
    rw [f_sub, f_sub, f_nsmul, f_nsmul, h1, dAm_sub, dAm_nsmul, ← ht]
    module
  obtain ⟨g, hg⟩ := qi_i0 f hf _ hx' _ hf'
  refine ⟨g, a + c, ?_, ?_⟩
  · rw [← hg]; module
  · rw [dA0_add, ← ha, show dA0 A c = 0 from hc, add_zero]

theorem chase_surj (hf : IsQuasiIso f) (p : Nat) (yB : (B.deg 0).carrier) (v : (B.deg 1).carrier)
    (hy : dA0 B yB = p • v) (hv : dA1 B v = 0) :
    ∃ (x : (A.deg 0).carrier) (u : (A.deg 1).carrier), dA0 A x = p • u ∧ dA1 A u = 0 ∧
      ∃ (y' : (B.deg (-1)).carrier) (w' : (B.deg 0).carrier),
        f.toFun 0 x - yB = dAm B y' + p • w' ∧ f.toFun 1 u - v = dA0 B w' := by
  obtain ⟨u, hu, wB, hw⟩ := qi_s1 f hf v hv
  have hu' : dA1 A u = 0 := hu
  have hpu : A.d 1 (p • u) = 0 := by
    show dA1 A (p • u) = 0
    rw [dA1_nsmul, hu', smul_zero]
  have hfpu : f.toFun 1 (p • u) = dA0 B (yB + p • wB) := by
    rw [f_nsmul, dA0_add, dA0_nsmul, hy, ← hw]; module
  obtain ⟨x0, hx0⟩ := qi_i1 f hf _ hpu _ hfpu
  have hc : B.d 0 (f.toFun 0 x0 - yB - p • wB) = 0 := by
    show dA0 B (f.toFun 0 x0 - yB - p • wB) = 0
    rw [dA0_sub, dA0_sub, dA0_nsmul, ← fd0, ← hx0, hy, f_nsmul, ← hw]; module
  obtain ⟨a, ha, t, ht⟩ := qi_s0 f hf _ hc
  refine ⟨x0 - a, u, ?_, hu', -t, wB, ?_, hw⟩
  · rw [dA0_sub, ← hx0, show dA0 A a = 0 from ha, sub_zero]
  · rw [f_sub, dAm_neg, ← ht]; module

end QI

def idHom (A : ZDGA) : ZDGAHom A A :=
  ⟨fun _ x => x, fun _ _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ _ _ => rfl⟩

theorem idQI (A : ZDGA) : IsQuasiIso (idHom A) := by
  have h : ∀ n (q : Cohom A n), mapCohom (idHom A) n q = q := by
    intro n q; induction q using Quot.ind; rfl
  intro n
  exact ⟨fun x y e => by rwa [h, h] at e, fun y => ⟨y, h n y⟩⟩

theorem qi_iff {A B : ZDGA} (f : ZDGAHom A B) (hf : IsQuasiIso f) {p : Nat} {MA MB : ZDGA}
    (hA : IsModPKoszul p A MA) (hB : IsModPKoszul p B MB) (R : RingObj) :
    IsCohom0Ring MA R ↔ IsCohom0Ring MB R := by
  let KA := KD.of hA
  let KB := KD.of hB
  have φex : ∀ z : (MA.deg 0).carrier, ∃ w, KB.x w = f.toFun 0 (KA.x z) ∧ KB.u w = f.toFun 1 (KA.u z) :=
    fun z => KB.mk' _ _
  choose φ hφx hφu using φex
  have hcoc : ∀ z, MA.d 0 z = 0 → MB.d 0 (φ z) = 0 := by
    intro z hz
    rw [KA.cocyc] at hz
    rw [KB.cocyc, hφx, hφu, ← fd0, hz.1, f_nsmul, ← fd1, hz.2, f_zero]
    exact ⟨rfl, rfl⟩
  refine transport MA MB φ hcoc ?_ ?_ ?_ ?_ ?_ ?_ R
  · apply KB.ext'
    · rw [hφx, KA.x_one, KB.x_one, f.map_one]
    · rw [hφu, KA.u_one, KB.u_one, f_zero]
  · intro a b
    apply KB.ext'
    · rw [KB.x_add, hφx, hφx, hφx, KA.x_add, f_add]
    · rw [KB.u_add, hφu, hφu, hφu, KA.u_add, f_add]
  · intro a b
    apply KB.ext'
    · rw [KB.x_mul, hφx, hφx, hφx, KA.x_mul]; exact f.map_mul 0 0 _ _
    · rw [KB.u_mul, hφu, hφx, hφu, hφu, hφx, KA.u_mul, f_add]
      exact congrArg₂ (· + ·) (f.map_mul 0 1 _ _) (f.map_mul 1 0 _ _)
  · intro a b ha hb h
    rw [cl0_eq] at h ⊢
    rw [KA.rel] at h
    rw [KB.rel]
    obtain ⟨y, w, h1, h2⟩ := h
    refine ⟨f.toFun (-1) y, f.toFun 0 w, ?_, ?_⟩
    · rw [hφx, hφx, ← f_sub, h1, f_add, f_nsmul, fdm]
    · rw [hφu, hφu, ← f_sub, h2, fd0]
  · intro a b ha hb h
    rw [cl0_eq] at h ⊢
    rw [KB.rel] at h
    rw [KA.rel]
    obtain ⟨yB, wB, h1, h2⟩ := h
    have ha' := (KA.cocyc a).mp ha
    have hb' := (KA.cocyc b).mp hb
    rw [hφx, hφx, ← f_sub] at h1
    rw [hφu, hφu, ← f_sub] at h2
    refine chase_inj f hf p _ _ ?_ ?_ yB wB h1 h2
    · rw [dA0_sub, ha'.1, hb'.1, smul_sub]
    · rw [dA1_sub, ha'.2, hb'.2, sub_zero]
  · intro b hb
    have hb' := (KB.cocyc b).mp hb
    obtain ⟨x, u, hx, hu, y', w', h1, h2⟩ := chase_surj f hf p _ _ hb'.1 hb'.2
    obtain ⟨a, hax, hau⟩ := KA.mk' x u
    have ha : MA.d 0 a = 0 := (KA.cocyc a).mpr ⟨by rw [hax, hau]; exact hx, by rw [hau]; exact hu⟩
    refine ⟨a, ha, (cl0_eq MB _ _).mpr ((KB.rel _ _).mpr ⟨y', w', ?_, ?_⟩)⟩
    · rw [hφx, hax]; exact h1
    · rw [hφu, hau]; exact h2

theorem qeq (p : Nat) {A B : ZDGA} (h : DGAQuasiIsoEquiv A B) :
    ∀ MA MB R, IsModPKoszul p A MA → IsModPKoszul p B MB → (IsCohom0Ring MA R ↔ IsCohom0Ring MB R) := by
  induction h with
  | refl A => intro MA MB R hA hB; exact qi_iff (idHom A) (idQI A) hA hB R
  | fwd f hf => intro MA MB R hA hB; exact qi_iff f hf hA hB R
  | bwd f hf => intro MA MB R hA hB; exact (qi_iff f hf hB hA R).symm
  | trans _ _ ih1 ih2 =>
    intro MA MC R hA hC
    exact (ih1 MA _ R hA (cone_kos _ p)).trans (ih2 _ MC R (cone_kos _ p) hC)

theorem part2 (p : Nat) : ∀ A B MA MB : ZDGA, ∀ RA RB : RingObj,
    DGAQuasiIsoEquiv A B → IsModPKoszul p A MA → IsModPKoszul p B MB →
    IsCohom0Ring MA RA → IsCohom0Ring MB RB → RingIso RA RB := by
  intro A B MA MB RA RB h hA hB hRA hRB
  exact iso2 MB RA RB ((qeq p h MA MB RA hA hB).mp hRA) hRB

end OMA.P_mo_387484

namespace OMA.P_mo_387484

section KE
variable (R : RingObj) [CRO R] (π : R.carrier)

abbrev Mt := Matrix (Fin 2) (Fin 2) R.carrier

def kS (n : Int) (X : Mt R) : Prop := ∀ i j : Fin 2, n ≠ (j.val : Int) - (i.val : Int) → X i j = 0

variable {R} in
theorem kS_add {n : Int} {X Y : Mt R} (hX : kS R n X) (hY : kS R n Y) : kS R n (X + Y) := by
  intro i j h; rw [Matrix.add_apply, hX i j h, hY i j h, add_zero]
variable {R} in
theorem kS_neg {n : Int} {X : Mt R} (hX : kS R n X) : kS R n (-X) := by
  intro i j h; rw [Matrix.neg_apply, hX i j h, neg_zero]
variable {R} in
theorem kS_sub {n : Int} {X Y : Mt R} (hX : kS R n X) (hY : kS R n Y) : kS R n (X - Y) := by
  intro i j h; rw [Matrix.sub_apply, hX i j h, hY i j h, sub_zero]
variable {R} in
theorem kS_zsmul {n : Int} (k : Int) {X : Mt R} (hX : kS R n X) : kS R n (k • X) := by
  intro i j h; rw [Matrix.smul_apply, hX i j h, smul_zero]
variable {R} in
theorem kS_congr {a b : Int} (h : a = b) {X : Mt R} (hX : kS R a X) : kS R b X := by subst h; exact hX
variable {R} in
theorem kS_mul {m n : Int} {X Y : Mt R} (hX : kS R m X) (hY : kS R n Y) : kS R (m + n) (X * Y) := by
  intro i j h
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have e0 : X i 0 * Y 0 j = 0 := by
    by_cases hm : m = ((0 : Fin 2).val : Int) - (i.val : Int)
    · rw [hY 0 j (by simp only [Fin.val_zero, Nat.cast_zero] at hm ⊢; omega), mul_zero]
    · rw [hX i 0 hm, zero_mul]
  have e1 : X i 1 * Y 1 j = 0 := by
    by_cases hm : m = ((1 : Fin 2).val : Int) - (i.val : Int)
    · rw [hY 1 j (by simp only [Fin.val_one, Nat.cast_one] at hm ⊢; omega), mul_zero]
    · rw [hX i 1 hm, zero_mul]
  rw [e0, e1, add_zero]

def kdeg (n : Int) : AbGrp where
  carrier := {X : Mt R // kS R n X}
  zero := ⟨0, fun _ _ _ => rfl⟩
  add := fun a b => ⟨a.1 + b.1, kS_add a.2 b.2⟩
  neg := fun a => ⟨-a.1, kS_neg a.2⟩
  add_assoc := fun a b c => Subtype.ext (add_assoc _ _ _)
  zero_add := fun a => Subtype.ext (zero_add _)
  add_left_neg := fun a => Subtype.ext (neg_add_cancel _)
  add_comm := fun a b => Subtype.ext (add_comm _ _)

def kvH (n : Int) : (kdeg R n).carrier →+ Mt R := AddMonoidHom.mk' (fun x => x.1) (fun _ _ => rfl)
@[simp] theorem kv_add {n : Int} (a b : (kdeg R n).carrier) : (a + b).1 = a.1 + b.1 := rfl
@[simp] theorem kv_zero {n : Int} : (0 : (kdeg R n).carrier).1 = 0 := rfl
@[simp] theorem kv_neg {n : Int} (a : (kdeg R n).carrier) : (-a).1 = -a.1 := rfl
@[simp] theorem kv_sub {n : Int} (a b : (kdeg R n).carrier) : (a - b).1 = a.1 - b.1 := map_sub (kvH R n) a b
@[simp] theorem kv_zsmul {n : Int} (k : Int) (a : (kdeg R n).carrier) : (k • a).1 = k • a.1 := map_zsmul (kvH R n) k a
@[simp] theorem kv_nsmul {n : Int} (k : Nat) (a : (kdeg R n).carrier) : (k • a).1 = k • a.1 := map_nsmul (kvH R n) k a

def kδ : Mt R := Matrix.of fun i j => if i = 0 ∧ j = 1 then π else 0

theorem kδS : kS R 1 (kδ R π) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [kδ]

theorem kδδ : kδ R π * kδ R π = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kδ, Matrix.mul_apply, Fin.sum_univ_two]

theorem dX_apply (X : Mt R) (i j : Fin 2) : (kδ R π * X) i j = if i = 0 then π * X 1 j else 0 := by
  fin_cases i <;> simp [kδ, Matrix.mul_apply, Fin.sum_univ_two]
theorem Xd_apply (X : Mt R) (i j : Fin 2) : (X * kδ R π) i j = if j = 1 then X i 0 * π else 0 := by
  fin_cases j <;> simp [kδ, Matrix.mul_apply, Fin.sum_univ_two]

def kdv (n : Int) (X : Mt R) : Mt R := kδ R π * X - signInt n • (X * kδ R π)

theorem kdS (n : Int) (X : Mt R) (hX : kS R n X) : kS R (n + 1) (kdv R π n X) :=
  kS_sub (kS_congr (add_comm 1 n) (kS_mul (kδS R π) hX)) (kS_zsmul _ (kS_mul hX (kδS R π)))

theorem kS1 : kS R 0 (1 : Mt R) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

def kdF (n : Int) (x : (kdeg R n).carrier) : (kdeg R (n + 1)).carrier := ⟨kdv R π n x.1, kdS R π n x.1 x.2⟩
def kmF (m n : Int) (x : (kdeg R m).carrier) (y : (kdeg R n).carrier) : (kdeg R (m + n)).carrier :=
  ⟨x.1 * y.1, kS_mul x.2 y.2⟩
def kone : (kdeg R 0).carrier := ⟨1, kS1 R⟩

theorem krec {a b : Int} (h : a = b) (z : (kdeg R a).carrier) :
    (@Eq.rec Int a (fun x _ => (kdeg R x).carrier) z b h).1 = z.1 := by subst h; rfl

theorem kdd (Y : Mt R) : kδ R π * (kδ R π * Y) = 0 := by rw [← mul_assoc, kδδ, zero_mul]

theorem kE_d_add : ∀ n (x y : (kdeg R n).carrier), kdF R π n (x + y) = kdF R π n x + kdF R π n y := by
  intro n x y; apply Subtype.ext; rw [kv_add]; simp only [kdF, kdv, kv_add, mul_add, add_mul, smul_add]; abel
theorem kE_d_sq : ∀ n (x : (kdeg R n).carrier), kdF R π (n + 1) (kdF R π n x) = 0 := by
  intro n x; apply Subtype.ext
  simp only [kdF, kdv, kv_zero, sI_succ]
  rcases sI_cases n with h | h <;>
    simp only [h, one_smul, neg_smul, neg_neg, mul_sub, sub_mul, mul_neg, neg_mul, mul_add, add_mul, mul_assoc,
      kδδ, kdd, mul_zero, zero_mul, sub_zero, zero_sub, neg_zero, sub_neg_eq_add] <;> abel
theorem kE_d_one : kdF R π 0 (kone R) = 0 := by
  apply Subtype.ext; simp [kdF, kdv, kone]
theorem kE_mal : ∀ m n (x : (kdeg R m).carrier) (y z : (kdeg R n).carrier),
    kmF R m n x (y + z) = kmF R m n x y + kmF R m n x z := by
  intro m n x y z; apply Subtype.ext; exact mul_add _ _ _
theorem kE_mar : ∀ m n (x y : (kdeg R m).carrier) (z : (kdeg R n).carrier),
    kmF R m n (x + y) z = kmF R m n x z + kmF R m n y z := by
  intro m n x y z; apply Subtype.ext; exact add_mul _ _ _
theorem kE_assoc : ∀ m n k x y z, @Eq.rec Int ((m + n) + k) (fun x _ => (kdeg R x).carrier)
    (kmF R (m + n) k (kmF R m n x y) z) (m + (n + k)) (Int.add_assoc m n k) = kmF R m (n + k) x (kmF R n k y z) := by
  intro m n k x y z; apply Subtype.ext; rw [krec]; exact mul_assoc _ _ _
theorem kE_one_mul : ∀ n x, @Eq.rec Int (0 + n) (fun x _ => (kdeg R x).carrier)
    (kmF R 0 n (kone R) x) n (Int.zero_add n) = x := by
  intro n x; apply Subtype.ext; rw [krec]; exact one_mul _
theorem kE_mul_one : ∀ n x, @Eq.rec Int (n + 0) (fun x _ => (kdeg R x).carrier)
    (kmF R n 0 x (kone R)) n (Int.add_zero n) = x := by
  intro n x; apply Subtype.ext; rw [krec]; exact mul_one _
theorem kE_d_mul : ∀ m n x y, kdF R π (m + n) (kmF R m n x y) =
    (@Eq.rec Int ((m + 1) + n) (fun x _ => (kdeg R x).carrier) (kmF R (m + 1) n (kdF R π m x) y) ((m + n) + 1)
      (by omega))
    + (signInt m) •
      (@Eq.rec Int (m + (n + 1)) (fun x _ => (kdeg R x).carrier) (kmF R m (n + 1) x (kdF R π n y)) ((m + n) + 1)
        (Int.add_assoc m n 1).symm) := by
  intro m n x y
  apply Subtype.ext
  rw [kv_add, kv_zsmul, krec, krec]
  simp only [kdF, kmF, kdv, sI_add]
  rcases sI_cases m with h | h <;> rcases sI_cases n with h' | h' <;>
    simp only [h, h', one_smul, neg_smul, neg_neg, mul_one, one_mul, mul_neg, neg_mul, mul_sub, sub_mul,
      mul_assoc, smul_sub, smul_neg] <;> abel

def kE : ZDGA where
  deg := kdeg R
  d := kdF R π
  d_add := kE_d_add R π
  d_sq := kE_d_sq R π
  one := kone R
  mul := kmF R
  d_one := kE_d_one R π
  mul_add_left := kE_mal R
  mul_add_right := kE_mar R
  mul_assoc := kE_assoc R
  one_mul := kE_one_mul R
  mul_one := kE_mul_one R
  d_mul := kE_d_mul R π

end KE

end OMA.P_mo_387484

namespace OMA.P_mo_387484

@[simp] theorem sI_m1 : signInt (-1) = -1 := rfl

section KE2
variable (R : RingObj) [CRO R] (π : R.carrier)

theorem m1_00 (x : (kdeg R (-1)).carrier) : x.1 0 0 = 0 := x.2 0 0 (by decide)
theorem m1_01 (x : (kdeg R (-1)).carrier) : x.1 0 1 = 0 := x.2 0 1 (by decide)
theorem m1_11 (x : (kdeg R (-1)).carrier) : x.1 1 1 = 0 := x.2 1 1 (by decide)
theorem z0_01 (x : (kdeg R 0).carrier) : x.1 0 1 = 0 := x.2 0 1 (by decide)
theorem z0_10 (x : (kdeg R 0).carrier) : x.1 1 0 = 0 := x.2 1 0 (by decide)
theorem p1_00 (x : (kdeg R 1).carrier) : x.1 0 0 = 0 := x.2 0 0 (by decide)
theorem p1_10 (x : (kdeg R 1).carrier) : x.1 1 0 = 0 := x.2 1 0 (by decide)
theorem p1_11 (x : (kdeg R 1).carrier) : x.1 1 1 = 0 := x.2 1 1 (by decide)

def mkM1 (r : R.carrier) : (kdeg R (-1)).carrier :=
  ⟨!![0, 0; r, 0], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
def mk0 (a b : R.carrier) : (kdeg R 0).carrier :=
  ⟨!![a, 0; 0, b], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩
def mkP1 (r : R.carrier) : (kdeg R 1).carrier :=
  ⟨!![0, r; 0, 0], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all⟩

theorem kextM1 {x y : (kdeg R (-1)).carrier} (h : x.1 1 0 = y.1 1 0) : x = y := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [m1_00, m1_01, m1_11, h]
theorem kext0 {x y : (kdeg R 0).carrier} (h1 : x.1 0 0 = y.1 0 0) (h2 : x.1 1 1 = y.1 1 1) : x = y := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [z0_01, z0_10, h1, h2]
theorem kextP1 {x y : (kdeg R 1).carrier} (h : x.1 0 1 = y.1 0 1) : x = y := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [p1_00, p1_10, p1_11, h]

theorem kdv_m1 (x : (kdeg R (-1)).carrier) (i j : Fin 2) :
    kdv R π (-1) x.1 i j = if i = 0 ∧ j = 0 then π * x.1 1 0 else if i = 1 ∧ j = 1 then π * x.1 1 0 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [kdv, dX_apply, Xd_apply, m1_00, m1_01, m1_11, CRO.comm (R := R) π, mul_comm]
theorem kdv_0 (x : (kdeg R 0).carrier) (i j : Fin 2) :
    kdv R π 0 x.1 i j = if i = 0 ∧ j = 1 then π * (x.1 1 1 - x.1 0 0) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [kdv, dX_apply, Xd_apply, z0_01, z0_10, mul_sub, mul_comm]
theorem kdv_1 (x : (kdeg R 1).carrier) : kdv R π 1 x.1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kdv, dX_apply, Xd_apply, p1_00, p1_10, p1_11]

theorem kE_isK : IsKoszulEndDGA R π (kE R π) := by
  refine ⟨fun x => x.1 1 0, fun x => (x.1 0 0, x.1 1 1), fun x => x.1 0 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h; exact kextM1 R h
  · intro r; exact ⟨mkM1 R r, rfl⟩
  · intro x y h
    exact kext0 R (congrArg Prod.fst h) (congrArg Prod.snd h)
  · intro ab; exact ⟨mk0 R ab.1 ab.2, rfl⟩
  · intro x y h; exact kextP1 R h
  · intro r; exact ⟨mkP1 R r, rfl⟩
  · intro n h1 h2 h3 x
    apply Subtype.ext; ext i j
    exact x.2 i j (by fin_cases i <;> fin_cases j <;> simp <;> omega)
  · show ((1 : Mt R) 0 0, (1 : Mt R) 1 1) = (R.one, R.one)
    simp
  · intro x y; rfl
  · intro x y; rfl
  · intro x y; rfl
  · intro x y
    show ((x.1 * y.1) 0 0, (x.1 * y.1) 1 1) = (R.mul (x.1 0 0) (y.1 0 0), R.mul (x.1 1 1) (y.1 1 1))
    simp [Matrix.mul_apply, Fin.sum_univ_two, z0_01 R x, z0_10 R x]
  · intro x y
    show (x.1 * y.1) 1 0 = R.mul (x.1 1 0) (y.1 0 0)
    simp [Matrix.mul_apply, Fin.sum_univ_two, m1_11 R x]
  · intro x y
    show (x.1 * y.1) 1 0 = R.mul (x.1 1 1) (y.1 1 0)
    simp [Matrix.mul_apply, Fin.sum_univ_two, z0_10 R x]
  · intro x y
    show (x.1 * y.1) 0 1 = R.mul (x.1 0 1) (y.1 1 1)
    simp [Matrix.mul_apply, Fin.sum_univ_two, p1_00 R x]
  · intro x y
    show (x.1 * y.1) 0 1 = R.mul (x.1 0 0) (y.1 0 1)
    simp [Matrix.mul_apply, Fin.sum_univ_two, z0_01 R x]
  · intro x y
    show ((x.1 * y.1) 0 0, (x.1 * y.1) 1 1) = (R.zero, R.mul (x.1 1 0) (y.1 0 1))
    simp [Matrix.mul_apply, Fin.sum_univ_two, m1_00 R x, m1_01 R x, m1_11 R x, p1_11 R y]
  · intro x y
    show ((x.1 * y.1) 0 0, (x.1 * y.1) 1 1) = (R.mul (x.1 0 1) (y.1 1 0), R.zero)
    simp [Matrix.mul_apply, Fin.sum_univ_two, p1_00 R x, p1_10 R x, p1_11 R x, m1_01 R y]
  · intro (x : (kdeg R (-1)).carrier)
    show (kdv R π (-1) x.1 0 0, kdv R π (-1) x.1 1 1) = (R.mul π (x.1 1 0), R.mul π (x.1 1 0))
    rw [kdv_m1, kdv_m1]; simp
  · intro (x : (kdeg R 0).carrier)
    show kdv R π 0 x.1 0 1 = R.mul π (R.add (x.1 1 1) (R.neg (x.1 0 0)))
    rw [kdv_0]; simp [sub_eq_add_neg]
  · intro x
    apply Subtype.ext
    exact kdv_1 R π x

end KE2

structure RD (R : RingObj) (π : R.carrier) (p : Nat) (hp : p ≥ 2) where
  res : R.carrier → (fpRing p hp).carrier
  one : res R.one = (fpRing p hp).one
  add : ∀ a b, res (R.add a b) = (fpRing p hp).add (res a) (res b)
  mul : ∀ a b, res (R.mul a b) = (fpRing p hp).mul (res a) (res b)
  surj : ∀ c, ∃ a, res a = c
  ker : ∀ a, res a = (fpRing p hp).zero ↔ ∃ b, a = R.mul π b
  nzd : ∀ x, R.mul π x = R.zero → x = R.zero

instance fpCRO (p : Nat) (hp : p ≥ 2) : CRO (fpRing p hp) :=
  ⟨fun a b => Fin.ext (by show (a.val * b.val) % p = (b.val * a.val) % p; rw [Nat.mul_comm])⟩

namespace RD
variable {R : RingObj} [CRO R] {π : R.carrier} {p : Nat} {hp : p ≥ 2} (D : RD R π p hp)
def hom : R.carrier →+ (fpRing p hp).carrier := AddMonoidHom.mk' D.res D.add
theorem r_add (a b : R.carrier) : D.res (a + b) = D.res a + D.res b := D.add a b
theorem r_mul (a b : R.carrier) : D.res (a * b) = D.res a * D.res b := D.mul a b
theorem r_one : D.res 1 = 1 := D.one
theorem r_zero : D.res 0 = 0 := map_zero D.hom
theorem r_sub (a b : R.carrier) : D.res (a - b) = D.res a - D.res b := map_sub D.hom a b
theorem r_neg (a : R.carrier) : D.res (-a) = - D.res a := map_neg D.hom a
theorem r_pi (b : R.carrier) : D.res (π * b) = 0 := (D.ker _).mpr ⟨b, rfl⟩
theorem r_ker (a : R.carrier) : D.res a = 0 ↔ ∃ b, a = π * b := D.ker a
theorem r_eq (a b : R.carrier) : D.res a = D.res b ↔ ∃ c, a - b = π * c := by
  rw [← D.r_ker, D.r_sub, sub_eq_zero]
theorem nzd' (D : RD R π p hp) (x : R.carrier) (h : π * x = 0) : x = 0 := D.nzd x h
end RD

end OMA.P_mo_387484

namespace OMA.P_mo_387484

theorem cohR0 (M : ZDGA) (R : RingObj) (φ : (M.deg 0).carrier → R.carrier)
    (hrel : ∀ x y, M.d 0 x = 0 → M.d 0 y = 0 → (φ x = φ y ↔ ∃ z, x - y = M.d (-1) z))
    (hadd : ∀ x y, M.d 0 x = 0 → M.d 0 y = 0 → φ (x + y) = R.add (φ x) (φ y))
    (hmul : ∀ x y, M.d 0 x = 0 → M.d 0 y = 0 → φ (m00 M x y) = R.mul (φ x) (φ y))
    (hone : φ M.one = R.one)
    (hsurj : ∀ r, ∃ x, M.d 0 x = 0 ∧ φ x = r) : IsCohom0Ring M R := by
  let g : Cohom M 0 → R.carrier :=
    Quot.lift (fun c => φ c.1) (fun a b h => (hrel a.1 b.1 a.2 b.2).mpr ((rel0 M a b).mp h))
  refine c0r_pack M R g ?_ ?_ ?_ ?_ ?_
  · intro q1 q2
    induction q1 using Quot.ind with
    | mk a =>
      induction q2 using Quot.ind with
      | mk b =>
        intro h
        exact (cl_eq M).mpr ((rel0 M a b).mpr ((hrel a.1 b.1 a.2 b.2).mp h))
  · intro r; obtain ⟨x, hx, h⟩ := hsurj r; exact ⟨Cl0 M x hx, h⟩
  · exact hone
  · intro x y hx hy; exact hadd x y hx hy
  · intro x y hx hy; exact hmul x y hx hy

theorem cohAb (M : ZDGA) (n : Int) (G : AbGrp) (φ : (M.deg n).carrier → G.carrier)
    (hrel : ∀ a b : Cocycle M n, (φ a.1 = φ b.1 ↔ CohomRel M n a b))
    (hadd : ∀ a b : Cocycle M n, φ (a.1 + b.1) = G.add (φ a.1) (φ b.1))
    (hsurj : ∀ r, ∃ a : Cocycle M n, φ a.1 = r) : IsCohomAb M n G := by
  let g : Cohom M n → G.carrier := Quot.lift (fun c => φ c.1) (fun a b h => (hrel a b).mpr h)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro q1 q2
    induction q1 using Quot.ind with
    | mk a =>
      induction q2 using Quot.ind with
      | mk b =>
        intro h
        exact Quot.sound ((hrel a b).mp h)
  · intro r; obtain ⟨a, h⟩ := hsurj r; exact ⟨Quot.mk _ a, h⟩
  · intro a b; exact hadd a b

theorem cohUnit (M : ZDGA) (n : Int) (h0 : ∀ x : (M.deg n).carrier, M.d n x = 0 → x = 0) : IsCohomAb M n unitAbGrp := by
  have h : ∀ a : Cocycle M n, a.1 = 0 := fun a => h0 a.1 a.2
  refine cohAb M n unitAbGrp (fun _ => PUnit.unit) ?_ (fun _ _ => rfl) (fun _ => ⟨⟨0, d_zero' M n⟩, rfl⟩)
  intro a b
  have : a = b := Subtype.ext ((h a).trans (h b).symm)
  subst this
  exact ⟨fun _ => (rel_equiv M n).refl a, fun _ => rfl⟩

theorem cohAb1 (M : ZDGA) (G : AbGrp) (φ : (M.deg 1).carrier → G.carrier)
    (hrel : ∀ x y, M.d 1 x = 0 → M.d 1 y = 0 → (φ x = φ y ↔ ∃ z, x - y = M.d 0 z))
    (hadd : ∀ x y, φ (x + y) = G.add (φ x) (φ y))
    (hsurj : ∀ r, ∃ x, M.d 1 x = 0 ∧ φ x = r) : IsCohomAb M 1 G := by
  refine cohAb M 1 G φ (fun a b => (hrel a.1 b.1 a.2 b.2).trans (rel1 M a b).symm) (fun a b => hadd a.1 b.1) ?_
  intro r; obtain ⟨x, hx, h⟩ := hsurj r; exact ⟨⟨x, hx⟩, h⟩

section KC
variable {R : RingObj} [CRO R] {π : R.carrier} {p : Nat} {hp : p ≥ 2}

theorem k0coc (D : RD R π p hp) (x : (kdeg R 0).carrier) (hx : kdF R π 0 x = 0) : x.1 1 1 = x.1 0 0 := by
  have h : kdv R π 0 x.1 0 1 = 0 := congrArg (fun v : (kdeg R 1).carrier => v.1 0 1) hx
  rw [kdv_0] at h; simp at h
  exact sub_eq_zero.mp (D.nzd' _ h)

theorem k0rel (D : RD R π p hp) (x y : (kdeg R 0).carrier) (hx : kdF R π 0 x = 0) (hy : kdF R π 0 y = 0) :
    D.res (x.1 0 0) = D.res (y.1 0 0) ↔ ∃ z : (kdeg R (-1)).carrier, x - y = kdF R π (-1) z := by
  have hx' := k0coc D x hx; have hy' := k0coc D y hy
  rw [D.r_eq]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨mkM1 R c, ?_⟩
    apply kext0
    · change x.1 0 0 - y.1 0 0 = kdv R π (-1) (mkM1 R c).1 0 0
      rw [kdv_m1]; simpa [mkM1] using hc
    · change x.1 1 1 - y.1 1 1 = kdv R π (-1) (mkM1 R c).1 1 1
      rw [kdv_m1, hx', hy']; simpa [mkM1] using hc
  · rintro ⟨z, hz⟩
    refine ⟨z.1 1 0, ?_⟩
    have h : x.1 0 0 - y.1 0 0 = kdv R π (-1) z.1 0 0 := congrArg (fun v : (kdeg R 0).carrier => v.1 0 0) hz
    rw [kdv_m1] at h; simpa using h

theorem kE_H0 (D : RD R π p hp) : IsCohom0Ring (kE R π) (fpRing p hp) := by
  refine cohR0 (kE R π) (fpRing p hp) (fun x : (kdeg R 0).carrier => D.res (x.1 0 0)) ?_ ?_ ?_ ?_ ?_
  · intro x y hx hy; exact k0rel D x y hx hy
  · intro x y _ _; exact D.add _ _
  · intro (x : (kdeg R 0).carrier) (y : (kdeg R 0).carrier) _ _
    show D.res ((x.1 * y.1) 0 0) = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, z0_01 R x, zero_mul, add_zero]
    exact D.mul _ _
  · show D.res ((1 : Mt R) 0 0) = _
    simpa using D.one
  · intro r
    obtain ⟨a, ha⟩ := D.surj r
    refine ⟨mk0 R a a, ?_, ?_⟩
    · apply kextP1
      change kdv R π 0 (mk0 R a a).1 0 1 = 0
      rw [kdv_0]; simp [mk0]
    · show D.res ((mk0 R a a).1 0 0) = r
      simpa [mk0] using ha

theorem k1rel (D : RD R π p hp) (x y : (kdeg R 1).carrier) :
    D.res (x.1 0 1) = D.res (y.1 0 1) ↔ ∃ z : (kdeg R 0).carrier, x - y = kdF R π 0 z := by
  rw [D.r_eq]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨mk0 R 0 c, ?_⟩
    apply kextP1
    change x.1 0 1 - y.1 0 1 = kdv R π 0 (mk0 R 0 c).1 0 1
    rw [kdv_0]; simpa [mk0] using hc
  · rintro ⟨z, hz⟩
    refine ⟨z.1 1 1 - z.1 0 0, ?_⟩
    have h : x.1 0 1 - y.1 0 1 = kdv R π 0 z.1 0 1 := congrArg (fun v : (kdeg R 1).carrier => v.1 0 1) hz
    rw [kdv_0] at h; simpa using h

theorem kE_H1 (D : RD R π p hp) : IsCohomAb (kE R π) 1 (fpRing p hp).toAbGrp := by
  refine cohAb1 (kE R π) _ (fun x : (kdeg R 1).carrier => D.res (x.1 0 1)) ?_ ?_ ?_
  · intro x y _ _; exact k1rel D x y
  · intro x y; exact D.add _ _
  · intro r
    obtain ⟨c, hc⟩ := D.surj r
    refine ⟨mkP1 R c, ?_, ?_⟩
    · apply Subtype.ext; exact kdv_1 R π _
    · show D.res ((mkP1 R c).1 0 1) = r
      simpa [mkP1] using hc

theorem km1coc (D : RD R π p hp) (x : (kdeg R (-1)).carrier) (hx : kdF R π (-1) x = 0) : x = 0 := by
  have h : kdv R π (-1) x.1 0 0 = 0 := congrArg (fun v : (kdeg R 0).carrier => v.1 0 0) hx
  rw [kdv_m1] at h; simp at h
  exact kextM1 R (D.nzd' _ h)

theorem kz (n : Int) (h1 : n ≠ -1) (h2 : n ≠ 0) (h3 : n ≠ 1) (x : (kdeg R n).carrier) : x = 0 := by
  apply Subtype.ext; ext i j
  exact x.2 i j (by fin_cases i <;> fin_cases j <;> simp <;> omega)

theorem kE_Hn (D : RD R π p hp) : ∀ n : Int, n ≠ 0 → n ≠ 1 → IsCohomAb (kE R π) n unitAbGrp := by
  intro n h0 h1
  apply cohUnit
  by_cases hm : n = -1
  · subst hm
    intro x hx; exact km1coc D x hx
  · intro x _; exact kz n hm h0 h1 x

end KC

end OMA.P_mo_387484

namespace OMA.P_mo_387484

theorem coneR0 {p : Nat} {A M : ZDGA} (K : KD p A M) (R : RingObj)
    (ψ : (A.deg 0).carrier → (A.deg 1).carrier → R.carrier)
    (hrel : ∀ x u x' u', dA0 A x = p • u → dA0 A x' = p • u' → dA1 A u = 0 → dA1 A u' = 0 →
      (ψ x u = ψ x' u' ↔ ∃ y w, x - x' = dAm A y + p • w ∧ u - u' = dA0 A w))
    (hadd : ∀ x u x' u', dA0 A x = p • u → dA0 A x' = p • u' → dA1 A u = 0 → dA1 A u' = 0 →
      ψ (x + x') (u + u') = R.add (ψ x u) (ψ x' u'))
    (hmul : ∀ x u x' u', dA0 A x = p • u → dA0 A x' = p • u' → dA1 A u = 0 → dA1 A u' = 0 →
      ψ (m00 A x x') (mu01 A x u' + mu10 A u x') = R.mul (ψ x u) (ψ x' u'))
    (hone : ψ A.one 0 = R.one)
    (hsurj : ∀ r, ∃ x u, dA0 A x = p • u ∧ dA1 A u = 0 ∧ ψ x u = r) : IsCohom0Ring M R := by
  refine cohR0 M R (fun z => ψ (K.x z) (K.u z)) ?_ ?_ ?_ ?_ ?_
  · intro z z' hz hz'
    obtain ⟨h1, h2⟩ := (K.cocyc z).mp hz
    obtain ⟨h1', h2'⟩ := (K.cocyc z').mp hz'
    rw [hrel _ _ _ _ h1 h1' h2 h2', K.rel]
  · intro z z' hz hz'
    obtain ⟨h1, h2⟩ := (K.cocyc z).mp hz
    obtain ⟨h1', h2'⟩ := (K.cocyc z').mp hz'
    show ψ (K.x (z + z')) (K.u (z + z')) = _
    rw [K.x_add, K.u_add]; exact hadd _ _ _ _ h1 h1' h2 h2'
  · intro z z' hz hz'
    obtain ⟨h1, h2⟩ := (K.cocyc z).mp hz
    obtain ⟨h1', h2'⟩ := (K.cocyc z').mp hz'
    show ψ (K.x (m00 M z z')) (K.u (m00 M z z')) = _
    rw [K.x_mul, K.u_mul]; exact hmul _ _ _ _ h1 h1' h2 h2'
  · show ψ (K.x M.one) (K.u M.one) = _
    rw [K.x_one, K.u_one]; exact hone
  · intro r
    obtain ⟨x, u, h1, h2, h3⟩ := hsurj r
    obtain ⟨z, hzx, hzu⟩ := K.mk' x u
    refine ⟨z, (K.cocyc z).mpr ⟨by rw [hzx, hzu]; exact h1, by rw [hzu]; exact h2⟩, ?_⟩
    show ψ (K.x z) (K.u z) = r
    rw [hzx, hzu]; exact h3

section KCone
variable {R : RingObj} [CRO R] {π : R.carrier}

def kdm (y : (kdeg R (-1)).carrier) : (kdeg R 0).carrier := kdF R π (-1) y

theorem kns (n : Int) (k : Nat) (a : (kdeg R n).carrier) (i j : Fin 2) : (k • a).1 i j = k • a.1 i j := by
  rw [kv_nsmul, Matrix.smul_apply]

theorem kc_coc (p : Nat) (x : (kdeg R 0).carrier) (u : (kdeg R 1).carrier) :
    kdF R π 0 x = p • u ↔ π * (x.1 1 1 - x.1 0 0) = p • u.1 0 1 := by
  constructor
  · intro h
    have h3 : kdv R π 0 x.1 0 1 = (p • u).1 0 1 := congrArg (fun v : (kdeg R 1).carrier => v.1 0 1) h
    rw [kns, kdv_0] at h3; simpa using h3
  · intro h
    apply kextP1
    change kdv R π 0 x.1 0 1 = (p • u).1 0 1
    rw [kns, kdv_0]; simpa using h

theorem kc_d1 (u : (kdeg R 1).carrier) : kdF R π 1 u = 0 := Subtype.ext (kdv_1 R π u)

theorem kc_bd (p : Nat) (x x' : (kdeg R 0).carrier) (u u' : (kdeg R 1).carrier) :
    (∃ (y : (kdeg R (-1)).carrier) (w : (kdeg R 0).carrier), x - x' = kdm (π := π) y + p • w ∧ u - u' = kdF R π 0 w) ↔
    ∃ r c d : R.carrier, x.1 0 0 - x'.1 0 0 = π * r + p • c ∧ x.1 1 1 - x'.1 1 1 = π * r + p • d ∧
      u.1 0 1 - u'.1 0 1 = π * (d - c) := by
  constructor
  · rintro ⟨y, w, h1, h2⟩
    refine ⟨y.1 1 0, w.1 0 0, w.1 1 1, ?_, ?_, ?_⟩
    · have h : x.1 0 0 - x'.1 0 0 = kdv R π (-1) y.1 0 0 + (p • w).1 0 0 :=
        congrArg (fun v : (kdeg R 0).carrier => v.1 0 0) h1
      rw [kdv_m1, kns] at h; simpa using h
    · have h : x.1 1 1 - x'.1 1 1 = kdv R π (-1) y.1 1 1 + (p • w).1 1 1 :=
        congrArg (fun v : (kdeg R 0).carrier => v.1 1 1) h1
      rw [kdv_m1, kns] at h; simpa using h
    · have h : u.1 0 1 - u'.1 0 1 = kdv R π 0 w.1 0 1 :=
        congrArg (fun v : (kdeg R 1).carrier => v.1 0 1) h2
      rw [kdv_0] at h; simpa using h
  · rintro ⟨r, c, d, h1, h2, h3⟩
    refine ⟨mkM1 R r, mk0 R c d, ?_, ?_⟩
    · apply kext0
      · change x.1 0 0 - x'.1 0 0 = kdv R π (-1) (mkM1 R r).1 0 0 + (p • mk0 R c d).1 0 0
        rw [kdv_m1, kns]; simpa [mkM1, mk0] using h1
      · change x.1 1 1 - x'.1 1 1 = kdv R π (-1) (mkM1 R r).1 1 1 + (p • mk0 R c d).1 1 1
        rw [kdv_m1, kns]; simpa [mkM1, mk0] using h2
    · apply kextP1
      change u.1 0 1 - u'.1 0 1 = kdv R π 0 (mk0 R c d).1 0 1
      rw [kdv_0]; simpa [mk0] using h3

theorem km00 (x y : (kdeg R 0).carrier) : (x.1 * y.1) 0 0 = x.1 0 0 * y.1 0 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, z0_01 R x, zero_mul, add_zero]
theorem km11 (x y : (kdeg R 0).carrier) : (x.1 * y.1) 1 1 = x.1 1 1 * y.1 1 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, z0_10 R x, zero_mul, zero_add]
theorem km01a (x : (kdeg R 0).carrier) (u : (kdeg R 1).carrier) : (x.1 * u.1) 0 1 = x.1 0 0 * u.1 0 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, z0_01 R x, zero_mul, add_zero]
theorem km01b (u : (kdeg R 1).carrier) (x : (kdeg R 0).carrier) : (u.1 * x.1) 0 1 = u.1 0 1 * x.1 1 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, p1_00 R u, zero_mul, zero_add]

variable {p : Nat} {hp : p ≥ 2}

theorem coneZ (D : RD R π p hp) (hP : ∀ s : R.carrier, p • s = π * s) {M : ZDGA} (K : KD p (kE R π) M) :
    IsCohom0Ring M (prodRing (fpRing p hp) (fpRing p hp)) := by
  refine coneR0 K _ (fun (x : (kdeg R 0).carrier) (_ : (kdeg R 1).carrier) =>
    ((D.res (x.1 0 0), D.res (x.1 1 1)) : (prodRing (fpRing p hp) (fpRing p hp)).carrier)) ?_ ?_ ?_ ?_ ?_
  · intro (x : (kdeg R 0).carrier) (u : (kdeg R 1).carrier) (x' : (kdeg R 0).carrier) (u' : (kdeg R 1).carrier) h1 h1' _ _
    have e1 := (kc_coc p x u).mp h1
    have e1' := (kc_coc p x' u').mp h1'
    rw [hP] at e1 e1'
    have hs := D.nzd' _ (by rw [mul_sub]; exact sub_eq_zero.mpr e1)
    have hs' := D.nzd' _ (by rw [mul_sub]; exact sub_eq_zero.mpr e1')
    show _ ↔ ∃ (y : (kdeg R (-1)).carrier) (w : (kdeg R 0).carrier), x - x' = kdm (π := π) y + p • w ∧ u - u' = kdF R π 0 w
    rw [kc_bd]
    refine Prod.ext_iff.trans ((and_congr (D.r_eq _ _) (D.r_eq _ _)).trans ?_)
    constructor
    · rintro ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩
      refine ⟨0, α, β, ?_, ?_, ?_⟩
      · rw [hP, hα]; ring
      · rw [hP, hβ]; ring
      · linear_combination hs' - hs + hβ - hα
    · rintro ⟨r, c, d, h1, h2, _⟩
      exact ⟨⟨r + c, by rw [h1, hP]; ring⟩, ⟨r + d, by rw [h2, hP]; ring⟩⟩
  · intro x u x' u' _ _ _ _
    exact Prod.ext (D.add _ _) (D.add _ _)
  · intro (x : (kdeg R 0).carrier) u (x' : (kdeg R 0).carrier) u' _ _ _ _
    show ((D.res ((x.1 * x'.1) 0 0), D.res ((x.1 * x'.1) 1 1)) : (prodRing (fpRing p hp) (fpRing p hp)).carrier) = _
    rw [km00, km11]
    exact Prod.ext (D.mul _ _) (D.mul _ _)
  · show ((D.res ((1 : Mt R) 0 0), D.res ((1 : Mt R) 1 1)) : (prodRing (fpRing p hp) (fpRing p hp)).carrier) = _
    simp only [Matrix.one_apply_eq]
    exact Prod.ext D.one D.one
  · rintro ⟨α, β⟩
    obtain ⟨a, ha⟩ := D.surj α
    obtain ⟨b, hb⟩ := D.surj β
    refine ⟨mk0 R a b, mkP1 R (b - a), ?_, kc_d1 _, ?_⟩
    · apply (kc_coc p _ _).mpr
      show π * (b - a) = p • (b - a)
      rw [hP]
    · show ((D.res ((mk0 R a b).1 0 0), D.res ((mk0 R a b).1 1 1)) : (prodRing (fpRing p hp) (fpRing p hp)).carrier) = _
      simp [mk0, ha, hb]

theorem coneRam (D : RD R π p hp) (Q q : R.carrier) (hQ : Q = π * q) (hP : ∀ s : R.carrier, p • s = π * (Q * s))
    {M : ZDGA} (K : KD p (kE R π) M) : IsCohom0Ring M (dualNumRing (fpRing p hp)) := by
  have cocE : ∀ (x : (kdeg R 0).carrier) (u : (kdeg R 1).carrier), kdF R π 0 x = p • u →
      x.1 1 1 = x.1 0 0 + Q * u.1 0 1 := by
    intro x u h
    have e1 := (kc_coc p x u).mp h
    rw [hP] at e1
    have := D.nzd' _ (by rw [mul_sub]; exact sub_eq_zero.mpr e1)
    linear_combination this
  have resb : ∀ (x : (kdeg R 0).carrier) (u : (kdeg R 1).carrier), kdF R π 0 x = p • u →
      D.res (x.1 1 1) = D.res (x.1 0 0) := by
    intro x u h
    rw [D.r_eq, cocE x u h, hQ]
    exact ⟨q * u.1 0 1, by ring⟩
  refine coneR0 K _ (fun (x : (kdeg R 0).carrier) (u : (kdeg R 1).carrier) =>
    ((D.res (x.1 0 0), D.res (u.1 0 1)) : (dualNumRing (fpRing p hp)).carrier)) ?_ ?_ ?_ ?_ ?_
  · intro (x : (kdeg R 0).carrier) (u : (kdeg R 1).carrier) (x' : (kdeg R 0).carrier) (u' : (kdeg R 1).carrier) h1 h1' _ _
    have hb := cocE x u h1
    have hb' := cocE x' u' h1'
    show _ ↔ ∃ (y : (kdeg R (-1)).carrier) (w : (kdeg R 0).carrier), x - x' = kdm (π := π) y + p • w ∧ u - u' = kdF R π 0 w
    rw [kc_bd]
    refine Prod.ext_iff.trans ((and_congr (D.r_eq _ _) (D.r_eq _ _)).trans ?_)
    constructor
    · rintro ⟨⟨α, hα⟩, ⟨σ, hσ⟩⟩
      refine ⟨α, 0, σ, ?_, ?_, ?_⟩
      · rw [hP, hα]; ring
      · rw [hP, hb, hb']; linear_combination hα + Q * hσ
      · rw [hσ]; ring
    · rintro ⟨r, c, d, h1, _, h3⟩
      exact ⟨⟨r + Q * c, by rw [h1, hP]; ring⟩, ⟨d - c, h3⟩⟩
  · intro x u x' u' _ _ _ _
    exact Prod.ext (D.add _ _) (D.add _ _)
  · intro (x : (kdeg R 0).carrier) (u : (kdeg R 1).carrier) (x' : (kdeg R 0).carrier) (u' : (kdeg R 1).carrier) _ h1' _ _
    show ((D.res ((x.1 * x'.1) 0 0), D.res ((x.1 * u'.1) 0 1 + (u.1 * x'.1) 0 1)) :
      (dualNumRing (fpRing p hp)).carrier) = _
    rw [km00, km01a, km01b]
    refine Prod.ext (D.mul _ _) ?_
    show D.res (x.1 0 0 * u'.1 0 1 + u.1 0 1 * x'.1 1 1) = D.res (x.1 0 0) * D.res (u'.1 0 1) + D.res (u.1 0 1) * D.res (x'.1 0 0)
    rw [D.r_add, D.r_mul, D.r_mul, resb x' u' h1']
  · show ((D.res ((1 : Mt R) 0 0), D.res ((0 : Mt R) 0 1)) : (dualNumRing (fpRing p hp)).carrier) = _
    simp only [Matrix.one_apply_eq, Matrix.zero_apply]
    exact Prod.ext D.one D.r_zero
  · rintro ⟨α, β⟩
    obtain ⟨a, ha⟩ := D.surj α
    obtain ⟨s, hs⟩ := D.surj β
    refine ⟨mk0 R a (a + Q * s), mkP1 R s, ?_, kc_d1 _, ?_⟩
    · apply (kc_coc p _ _).mpr
      show π * (a + Q * s - a) = p • s
      rw [hP]; ring
    · show ((D.res ((mk0 R a (a + Q * s)).1 0 0), D.res ((mkP1 R s).1 0 1)) : (dualNumRing (fpRing p hp)).carrier) = _
      simp [mk0, mkP1, ha, hs]

end KCone

end OMA.P_mo_387484

namespace OMA.P_mo_387484

section BL
variable (B : ZDGA)

theorem dm_m11 (y : (B.deg (-1)).carrier) (u : (B.deg 1).carrier) (hu : B.d 1 u = 0) :
    mu01 B (dAm B y) u = dA0 B (B.mul (-1) 1 y u) := by
  have h := dmul' B (-1) 1 y u
  rw [hu] at h
  simp only [mul_zero', tr_zero, smul_zero, add_zero, tr_rfl'] at h
  exact h.symm

theorem dm_1m1 (u : (B.deg 1).carrier) (y : (B.deg (-1)).carrier) (hu : B.d 1 u = 0) :
    mu10 B u (dAm B y) = dA0 B (- B.mul 1 (-1) u y) := by
  have h := dmul' B 1 (-1) u y
  rw [hu] at h
  simp only [zero_mul', tr_zero, zero_add, sI_one, neg_smul, one_smul] at h
  have h2 : B.d 0 (B.mul 1 (-1) u y) = - mu10 B u (dAm B y) := h
  rw [show dA0 B (- B.mul 1 (-1) u y) = - B.d 0 (B.mul 1 (-1) u y) from d_neg' B 0 _, h2, neg_neg]

theorem dco01 (x : (B.deg 0).carrier) (u : (B.deg 1).carrier) (hx : B.d 0 x = 0) (hu : B.d 1 u = 0) :
    B.d 1 (mu01 B x u) = 0 := by
  have h := dmul' B 0 1 x u
  rw [hx, hu] at h
  simp only [zero_mul', mul_zero', tr_zero, smul_zero, add_zero] at h
  exact h

theorem dco10 (u : (B.deg 1).carrier) (x : (B.deg 0).carrier) (hu : B.d 1 u = 0) (hx : B.d 0 x = 0) :
    B.d 1 (mu10 B u x) = 0 := by
  have h := dmul' B 1 0 u x
  rw [hx, hu] at h
  simp only [zero_mul', mul_zero', tr_zero, smul_zero, add_zero] at h
  exact h

theorem mu01_one (u : (B.deg 1).carrier) : mu01 B B.one u = u := one_mul'' B 1 u
theorem mu10_one (u : (B.deg 1).carrier) : mu10 B u B.one = u := mul_one'' B 1 u
theorem mu01_addL (x x' : (B.deg 0).carrier) (u : (B.deg 1).carrier) :
    mu01 B (x + x') u = mu01 B x u + mu01 B x' u := mul_addR B 0 1 x x' u
theorem mu10_addR (u : (B.deg 1).carrier) (x x' : (B.deg 0).carrier) :
    mu10 B u (x + x') = mu10 B u x + mu10 B u x' := mul_addL B 1 0 u x x'
theorem mu01_ns (k : Nat) (x : (B.deg 0).carrier) (u : (B.deg 1).carrier) :
    mu01 B (k • x) u = k • mu01 B x u := nsmul_mul' B 0 1 k x u
theorem mu10_ns (k : Nat) (u : (B.deg 1).carrier) (x : (B.deg 0).carrier) :
    mu10 B u (k • x) = k • mu10 B u x := mul_nsmul' B 1 0 k u x

end BL

theorem fp_nat_val (p : Nat) (hp : p ≥ 2) (k : Nat) : (k • (1 : (fpRing p hp).carrier)).val = k % p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [succ_nsmul]
    show ((k • (1 : (fpRing p hp).carrier)).val + 1 % p) % p = (k + 1) % p
    rw [ih, ← Nat.add_mod]

theorem fp_nat (p : Nat) (hp : p ≥ 2) (t : (fpRing p hp).carrier) : t.val • (1 : (fpRing p hp).carrier) = t :=
  Fin.ext ((fp_nat_val p hp t.val).trans (Nat.mod_eq_of_lt t.isLt))

theorem fp_smul (p : Nat) (hp : p ≥ 2) (t s : (fpRing p hp).carrier) : t.val • s = t * s := by
  rw [← smul_one_mul, fp_nat]

theorem Bcone {p : Nat} {hp : p ≥ 2} (B : ZDGA) (htor : ∀ n x, nsmul (B.deg n) p x = (B.deg n).zero)
    (H0 : IsCohom0Ring B (fpRing p hp)) (H1 : IsCohomAb B 1 (fpRing p hp).toAbGrp)
    (MB : ZDGA) (hk : IsModPKoszul p B MB) : IsCohom0Ring MB (dualNumRing (fpRing p hp)) := by
  obtain ⟨g, gi, gs, g1, gadd, gmul⟩ := c0r_unpack B _ H0
  obtain ⟨e, ei, es, eadd⟩ := H1
  have tor : ∀ n (x : (B.deg n).carrier), p • x = 0 := fun n x => htor n x
  classical
  let G : (B.deg 0).carrier → (fpRing p hp).carrier := fun x => if h : B.d 0 x = 0 then g (Cl0 B x h) else 0
  let E : (B.deg 1).carrier → (fpRing p hp).carrier := fun u => if h : B.d 1 u = 0 then e (Cl1 B u h) else 0
  have Gd : ∀ x (hx : B.d 0 x = 0), G x = g (Cl0 B x hx) := fun x hx => dif_pos hx
  have Ed : ∀ u (hu : B.d 1 u = 0), E u = e (Cl1 B u hu) := fun u hu => dif_pos hu
  have c1add : ∀ {u v : (B.deg 1).carrier}, B.d 1 u = 0 → B.d 1 v = 0 → B.d 1 (u + v) = 0 :=
    fun hu hv => by rw [d_add', hu, hv, add_zero]
  have Gadd : ∀ x y, B.d 0 x = 0 → B.d 0 y = 0 → G (x + y) = G x + G y := by
    intro x y hx hy
    rw [Gd _ (dcoc_add B hx hy), Gd x hx, Gd y hy]; exact gadd x y hx hy
  have Eadd : ∀ u v, B.d 1 u = 0 → B.d 1 v = 0 → E (u + v) = E u + E v := by
    intro u v hu hv
    rw [Ed _ (c1add hu hv), Ed u hu, Ed v hv]; exact eadd ⟨u, hu⟩ ⟨v, hv⟩
  have Grel : ∀ x y, B.d 0 x = 0 → B.d 0 y = 0 → (G x = G y ↔ ∃ z, x - y = B.d (-1) z) := by
    intro x y hx hy
    rw [Gd x hx, Gd y hy]
    exact ⟨fun h => (cl0_eq B hx hy).mp (gi _ _ h), fun h => congrArg g ((cl0_eq B hx hy).mpr h)⟩
  have Erel : ∀ u v, B.d 1 u = 0 → B.d 1 v = 0 → (E u = E v ↔ ∃ z, u - v = B.d 0 z) := by
    intro u v hu hv
    rw [Ed u hu, Ed v hv]
    exact ⟨fun h => (cl1_eq B hu hv).mp (ei _ _ h), fun h => congrArg e ((cl1_eq B hu hv).mpr h)⟩
  have E0 : E 0 = 0 := by
    have h := Eadd 0 0 (d_zero' B 1) (d_zero' B 1)
    rw [add_zero] at h
    linear_combination -h
  have G0 : G 0 = 0 := by
    have h := Gadd 0 0 (d_zero' B 0) (d_zero' B 0)
    rw [add_zero] at h
    linear_combination -h
  have G1 : G B.one = 1 := by rw [Gd _ B.d_one]; exact g1
  have Ebd : ∀ z, E (dA0 B z) = 0 := by
    intro z
    rw [← E0]
    exact (Erel (dA0 B z) 0 (dd B 0 z) (d_zero' B 1)).mpr ⟨z, by rw [sub_zero]; rfl⟩
  have Ebd' : ∀ z, E (B.d 0 z) = 0 := Ebd
  have nsc0 : ∀ (k : Nat) (x : (B.deg 0).carrier), B.d 0 x = 0 → B.d 0 (k • x) = 0 :=
    fun k x hx => by rw [d_nsmul', hx, smul_zero]
  have nsc1 : ∀ (k : Nat) (u : (B.deg 1).carrier), B.d 1 u = 0 → B.d 1 (k • u) = 0 :=
    fun k u hu => by rw [d_nsmul', hu, smul_zero]
  have Ens : ∀ (k : Nat) u, B.d 1 u = 0 → E (k • u) = k • E u := by
    intro k u hu
    induction k with
    | zero => rw [zero_smul, zero_smul]; exact E0
    | succ k ih => rw [succ_nsmul, succ_nsmul, Eadd _ _ (nsc1 k u hu) hu, ih]
  have Gns : ∀ (k : Nat), G (k • B.one) = k • (1 : (fpRing p hp).carrier) := by
    intro k
    induction k with
    | zero => rw [zero_smul, zero_smul]; exact G0
    | succ k ih => rw [succ_nsmul, succ_nsmul, Gadd _ _ (nsc0 k _ B.d_one) B.d_one, ih, G1]
  have decomp : ∀ x, B.d 0 x = 0 → ∃ y, x = (G x).val • B.one + dAm B y := by
    intro x hx
    have h : G x = G ((G x).val • B.one) := by rw [Gns, fp_nat]
    obtain ⟨y, hy⟩ := (Grel _ _ hx (nsc0 _ _ B.d_one)).mp h
    exact ⟨y, by rw [← sub_eq_iff_eq_add']; exact hy⟩
  have Lmod : ∀ x u, B.d 0 x = 0 → B.d 1 u = 0 → E (mu01 B x u) = G x * E u := by
    intro x u hx hu
    obtain ⟨y, hy⟩ := decomp x hx
    have h2 : mu01 B x u = (G x).val • u + dA0 B (B.mul (-1) 1 y u) := by
      conv_lhs => rw [hy]
      rw [mu01_addL, mu01_ns, mu01_one, dm_m11 B y u hu]
    rw [h2]
    refine (Eadd _ _ (nsc1 _ _ hu) (dd B 0 _)).trans ?_
    rw [Ebd', add_zero, Ens _ _ hu]
    exact fp_smul p hp _ _
  have Rmod : ∀ u x, B.d 1 u = 0 → B.d 0 x = 0 → E (mu10 B u x) = E u * G x := by
    intro u x hu hx
    obtain ⟨y, hy⟩ := decomp x hx
    have h2 : mu10 B u x = (G x).val • u + dA0 B (- B.mul 1 (-1) u y) := by
      conv_lhs => rw [hy]
      rw [mu10_addR, mu10_ns, mu10_one, dm_1m1 B u y hu]
    rw [h2]
    refine (Eadd _ _ (nsc1 _ _ hu) (dd B 0 _)).trans ?_
    rw [Ebd', add_zero, Ens _ _ hu]
    exact (fp_smul p hp _ _).trans (mul_comm _ _)
  refine coneR0 (KD.of hk) _ (fun x u => ((G x, E u) : (dualNumRing (fpRing p hp)).carrier)) ?_ ?_ ?_ ?_ ?_
  · intro x u x' u' h1 h1' h2 h2'
    rw [tor] at h1 h1'
    refine Prod.ext_iff.trans ((and_congr (Grel _ _ h1 h1') (Erel _ _ h2 h2')).trans ?_)
    constructor
    · rintro ⟨⟨y, hy⟩, ⟨w, hw⟩⟩
      exact ⟨y, w, by rw [tor, add_zero]; exact hy, hw⟩
    · rintro ⟨y, w, hy, hw⟩
      rw [tor, add_zero] at hy
      exact ⟨⟨y, hy⟩, ⟨w, hw⟩⟩
  · intro x u x' u' h1 h1' h2 h2'
    rw [tor] at h1 h1'
    exact Prod.ext (Gadd _ _ h1 h1') (Eadd _ _ h2 h2')
  · intro x u x' u' h1 h1' h2 h2'
    rw [tor] at h1 h1'
    refine Prod.ext ?_ ?_
    · show G (m00 B x x') = G x * G x'
      rw [Gd _ (dcoc_mul B h1 h1'), Gd x h1, Gd x' h1']; exact gmul x x' h1 h1'
    · show E (mu01 B x u' + mu10 B u x') = G x * E u' + E u * G x'
      rw [Eadd _ _ (dco01 B x u' h1 h2') (dco10 B u x' h2 h1'), Lmod _ _ h1 h2', Rmod _ _ h2 h1']
  · exact Prod.ext G1 E0
  · rintro ⟨α, β⟩
    obtain ⟨q0, hq0⟩ := gs α
    obtain ⟨q1, hq1⟩ := es β
    induction q0 using Quot.ind with
    | mk a =>
      induction q1 using Quot.ind with
      | mk b =>
        refine ⟨a.1, b.1, ?_, b.2, ?_⟩
        · rw [tor]; exact a.2
        · exact Prod.ext ((Gd a.1 a.2).trans hq0) ((Ed b.1 b.2).trans hq1)

theorem fp_sq {p : Nat} (hpr : IsPrimeNat p) (a : (fpRing p hpr.1).carrier)
    (h : (fpRing p hpr.1).mul a a = (fpRing p hpr.1).zero) : a = (fpRing p hpr.1).zero := by
  have h1 : (a.val * a.val) % p = 0 := congrArg Fin.val h
  have h2 : p ∣ a.val := (hpr.2 _ _ (Nat.dvd_of_mod_eq_zero h1)).elim id id
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt h2 a.isLt)

theorem noIso {p : Nat} (hpr : IsPrimeNat p) :
    ¬ RingIso (prodRing (fpRing p hpr.1) (fpRing p hpr.1)) (dualNumRing (fpRing p hpr.1)) := by
  rintro ⟨f, _, fadd, fmul, finj, fsurj⟩
  let fH := AddMonoidHom.mk' f fadd
  have f0 : f 0 = 0 := map_zero fH
  obtain ⟨x, hx⟩ := fsurj ((fpRing p hpr.1).zero, (fpRing p hpr.1).one)
  have hsq : f ((prodRing (fpRing p hpr.1) (fpRing p hpr.1)).mul x x) = f 0 := by
    rw [fmul, hx, f0]
    show (((fpRing p hpr.1).mul (fpRing p hpr.1).zero (fpRing p hpr.1).zero,
      (fpRing p hpr.1).add ((fpRing p hpr.1).mul (fpRing p hpr.1).zero (fpRing p hpr.1).one)
        ((fpRing p hpr.1).mul (fpRing p hpr.1).one (fpRing p hpr.1).zero)) : (dualNumRing (fpRing p hpr.1)).carrier) = 0
    simp only [ro_mul, ag_add, ag_zero, ro_one, mul_zero, zero_mul, add_zero]
    rfl
  have hx0 := finj _ _ hsq
  have a1 := fp_sq hpr x.1 (congrArg Prod.fst hx0)
  have a2 := fp_sq hpr x.2 (congrArg Prod.snd hx0)
  have : x = 0 := Prod.ext a1 a2
  rw [this, f0] at hx
  have h3 : (1 % p) = 0 := (congrArg (fun z => (Prod.snd z).val) hx).symm
  have := hpr.1
  rw [Nat.mod_eq_of_lt (by omega)] at h3
  omega

theorem notEq {p : Nat} (hpr : IsPrimeNat p) (EZ X : ZDGA)
    (hZ : ∀ MZ, IsModPKoszul p EZ MZ → IsCohom0Ring MZ (prodRing (fpRing p hpr.1) (fpRing p hpr.1)))
    (hX : ∀ MX, IsModPKoszul p X MX → IsCohom0Ring MX (dualNumRing (fpRing p hpr.1))) :
    ¬ DGAQuasiIsoEquiv EZ X := fun h =>
  noIso hpr (part2 p EZ X (cone EZ p) (cone X p) _ _ h (cone_kos EZ p) (cone_kos X p)
    (hZ _ (cone_kos EZ p)) (hX _ (cone_kos X p)))

end OMA.P_mo_387484

namespace OMA.P_mo_387484

instance intCRO : CRO intRing := ⟨Int.mul_comm⟩

def ofCR (T : Type) [CommRing T] : RingObj where
  carrier := T
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := add_assoc
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  add_comm := add_comm
  one := 1
  mul := fun a b => a * b
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  right_distrib := add_mul

theorem ofCR_ns (T : Type) [CommRing T] (k : Nat) (x : T) : nsmul (ofCR T).toAbGrp k x = k • x := by
  induction k with
  | zero => rw [zero_smul]; rfl
  | succ k ih => rw [succ_nsmul, ← ih]; rfl

theorem ofCR_pow (T : Type) [CommRing T] (k : Nat) (x : T) : ringPow (ofCR T) x k = x ^ k := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ, ← ih]; rfl

section ZR
variable {T : Type} [CommRing T] {p : Nat} [NeZero p] (hp : p ≥ 2) (φ : T →+* ZMod p)

def zres (x : T) : (fpRing p hp).carrier := ⟨(φ x).val, ZMod.val_lt _⟩

theorem zres_one : zres hp φ 1 = (fpRing p hp).one :=
  Fin.ext (by show (φ 1).val = 1 % p; rw [map_one, ZMod.val_one_eq_one_mod])
theorem zres_add (a b : T) : zres hp φ (a + b) = (fpRing p hp).add (zres hp φ a) (zres hp φ b) :=
  Fin.ext (by show (φ (a + b)).val = ((φ a).val + (φ b).val) % p; rw [map_add, ZMod.val_add])
theorem zres_mul (a b : T) : zres hp φ (a * b) = (fpRing p hp).mul (zres hp φ a) (zres hp φ b) :=
  Fin.ext (by show (φ (a * b)).val = ((φ a).val * (φ b).val) % p; rw [map_mul, ZMod.val_mul])
theorem zres_surj (hs : ∀ c : ZMod p, ∃ a, φ a = c) : ∀ c, ∃ a, zres hp φ a = c := by
  intro c
  obtain ⟨a, ha⟩ := hs (c.val : ZMod p)
  refine ⟨a, Fin.ext ?_⟩
  show (φ a).val = c.val
  rw [ha, ZMod.val_natCast, Nat.mod_eq_of_lt c.isLt]
theorem zres_ker (a : T) : zres hp φ a = (fpRing p hp).zero ↔ φ a = 0 :=
  Fin.ext_iff.trans (ZMod.val_eq_zero _)
end ZR

def DZ (p : Nat) [NeZero p] (hp : p ≥ 2) : RD intRing (Int.ofNat p) p hp where
  res := zres (T := ℤ) hp (Int.castRingHom (ZMod p))
  one := zres_one (T := ℤ) hp _
  add := zres_add (T := ℤ) hp _
  mul := zres_mul (T := ℤ) hp _
  surj := zres_surj (T := ℤ) hp _ (fun c => ⟨(c.val : ℤ), by simp⟩)
  ker := by
    intro (a : ℤ)
    refine (zres_ker (T := ℤ) hp _ a).trans ?_
    show ((a : ZMod p) = 0) ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Iff.rfl
  nzd := by
    intro (x : ℤ) h
    have h2 : (p : ℤ) * x = 0 := h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · have : p = 0 := by exact_mod_cast h3
      omega
    · exact h3

theorem zns (k : Nat) (s : Int) : nsmul intRing.toAbGrp k s = intRing.mul (Int.ofNat k) s := by
  induction k with
  | zero => show (0 : Int) = ((0 : Nat) : Int) * s; simp
  | succ k ih =>
    show Int.add (nsmul intRing.toAbGrp k s) s = intRing.mul (Int.ofNat (k + 1)) s
    rw [ih]
    show (k : Int) * s + s = ((k + 1 : Nat) : Int) * s
    push_cast; ring

theorem zhP (p : Nat) : ∀ s : intRing.carrier, p • s = intRing.mul (Int.ofNat p) s := fun s => zns p s

section CEN
variable {R : RingObj} [CRO R] {π : R.carrier}

theorem scal_comm (c : R.carrier) (Y : Mt R) : (mk0 R c c).1 * Y = Y * (mk0 R c c).1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mk0, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem kE_cent {p : Nat} {hp : p ≥ 2} (D : RD R π p hp) : IsCentralizer0Ring (kE R π) R := by
  refine ⟨fun c => mk0 R c c, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    have := congrArg (fun v : (kdeg R 0).carrier => v.1 0 0) h
    simpa [mk0] using this
  · apply kext0 <;> simp [mk0] <;> rfl
  · intro x y; apply kext0 <;> simp [mk0] <;> rfl
  · intro x y
    apply Subtype.ext
    change (mk0 R (R.mul x y) (R.mul x y)).1 = (mk0 R x x).1 * (mk0 R y y).1
    ext i j; fin_cases i <;> fin_cases j <;> simp [mk0, Matrix.mul_apply, Fin.sum_univ_two]
  · intro (z : (kdeg R 0).carrier)
    constructor
    · rintro ⟨hd, -, -, -⟩
      exact ⟨z.1 0 0, kext0 R (by simp [mk0]) (by simp [mk0]; exact (k0coc D z hd).symm)⟩
    · rintro ⟨c, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply kextP1
        change kdv R π 0 (mk0 R c c).1 0 1 = 0
        rw [kdv_0]; simp [mk0]
      · intro (y : (kdeg R (-1)).carrier)
        apply Subtype.ext
        change (mk0 R c c).1 * y.1 = y.1 * (mk0 R c c).1
        exact scal_comm c y.1
      · intro (y : (kdeg R 0).carrier)
        apply Subtype.ext
        change (mk0 R c c).1 * y.1 = y.1 * (mk0 R c c).1
        exact scal_comm c y.1
      · intro (y : (kdeg R 1).carrier)
        apply Subtype.ext
        change (mk0 R c c).1 * y.1 = y.1 * (mk0 R c c).1
        exact scal_comm c y.1

theorem kE_tor (p : Nat) (hc : ∀ x, nsmul R.toAbGrp p x = R.zero) :
    ∀ n (x : ((kE R π).deg n).carrier), nsmul ((kE R π).deg n) p x = ((kE R π).deg n).zero := by
  intro n (x : (kdeg R n).carrier)
  apply Subtype.ext; ext i j
  show (p • x).1 i j = 0
  rw [kns]; exact hc _

end CEN

noncomputable def polyECR (p : Nat) [NeZero p] (hp : p ≥ 2) : EqualCharParamRing p hp where
  R := ofCR (Polynomial (ZMod p))
  mul_comm := fun (a b : Polynomial (ZMod p)) => mul_comm a b
  char_p := by
    intro (x : Polynomial (ZMod p))
    refine (ofCR_ns _ p x).trans ?_
    show p • x = 0
    ext n
    simp [nsmul_eq_mul]
  t := (Polynomial.X : Polynomial (ZMod p))
  t_nzd := by
    intro (x : Polynomial (ZMod p)) h
    have h2 : (Polynomial.X : Polynomial (ZMod p)) * x = 0 := h
    show x = 0
    ext n
    have := congrArg (fun f : Polynomial (ZMod p) => f.coeff (n + 1)) h2
    simpa [Polynomial.coeff_X_mul] using this
  res := zres (T := Polynomial (ZMod p)) hp Polynomial.constantCoeff
  res_one := zres_one (T := Polynomial (ZMod p)) hp _
  res_add := zres_add (T := Polynomial (ZMod p)) hp _
  res_mul := zres_mul (T := Polynomial (ZMod p)) hp _
  res_surj := zres_surj (T := Polynomial (ZMod p)) hp _
    (fun c => ⟨Polynomial.C c, by rw [Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero]⟩)
  ker_res := by
    intro (a : Polynomial (ZMod p))
    refine (zres_ker (T := Polynomial (ZMod p)) hp _ a).trans ?_
    rw [Polynomial.constantCoeff_apply, ← Polynomial.X_dvd_iff]
    exact Iff.rfl

section RAM
variable (p : Nat) (e : Nat)

noncomputable abbrev Pe : Polynomial ℤ := Polynomial.X ^ e - Polynomial.C (p : ℤ)
abbrev Te := AdjoinRoot (Pe p e)

theorem pe_ev (he : e ≥ 2) : Polynomial.eval₂ (Int.castRingHom (ZMod p)) (0 : ZMod p) (Pe p e) = 0 := by
  have : e ≠ 0 := by omega
  simp [Pe, Polynomial.eval₂_sub, zero_pow this]

noncomputable def phiE (he : e ≥ 2) : Te p e →+* ZMod p :=
  AdjoinRoot.lift (Int.castRingHom (ZMod p)) 0 (pe_ev p e he)

theorem root_pow : (AdjoinRoot.root (Pe p e)) ^ e = AdjoinRoot.of (Pe p e) (p : ℤ) := by
  have h := AdjoinRoot.mk_self (f := Pe p e)
  rw [Pe, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  exact h

noncomputable def ramRing [NeZero p] (hp : p ≥ 2) (he : e ≥ 2) : RamifiedExtRing p hp e where
  A := ofCR (Te p e)
  mul_comm := fun (a b : Te p e) => mul_comm a b
  pi := AdjoinRoot.root (Pe p e)
  pi_nzd := by
    intro (x : Te p e) h
    have h2 : AdjoinRoot.root (Pe p e) * x = 0 := h
    show x = 0
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← AdjoinRoot.mk_X, ← map_mul, AdjoinRoot.mk_eq_zero] at h2
    obtain ⟨g, hg⟩ := h2
    have h0 := congrArg (Polynomial.eval 0) hg
    have e0 : e ≠ 0 := by omega
    simp [Pe, zero_pow e0] at h0
    have hg0 : g.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      rcases h0 with h0 | h0
      · exact absurd h0 (NeZero.ne p)
      · exact h0
    obtain ⟨g', rfl⟩ := Polynomial.X_dvd_iff.mpr hg0
    have : f = Pe p e * g' := by
      apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℤ))
      rw [hg]; ring
    rw [AdjoinRoot.mk_eq_zero]
    exact ⟨g', this⟩
  res := zres (T := Te p e) hp (phiE p e he)
  res_one := zres_one (T := Te p e) hp _
  res_add := zres_add (T := Te p e) hp _
  res_mul := zres_mul (T := Te p e) hp _
  res_surj := zres_surj (T := Te p e) hp _ (fun c => ⟨(c.val : Te p e), by simp⟩)
  ker_res := by
    intro (a : Te p e)
    refine (zres_ker (T := Te p e) hp _ a).trans ?_
    constructor
    · intro h
      obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
      rw [phiE, AdjoinRoot.lift_mk, Polynomial.eval₂_at_zero] at h
      simp only [eq_intCast] at h
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      refine ⟨AdjoinRoot.mk _ f.divX + AdjoinRoot.root (Pe p (e' + 1)) ^ e' * AdjoinRoot.of (Pe p (e' + 1)) k, ?_⟩
      show AdjoinRoot.mk _ f = AdjoinRoot.root (Pe p (e' + 1)) *
        (AdjoinRoot.mk _ f.divX + AdjoinRoot.root (Pe p (e' + 1)) ^ e' * AdjoinRoot.of (Pe p (e' + 1)) k)
      conv_lhs => rw [← Polynomial.X_mul_divX_add f]
      rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, hk, map_mul, ← root_pow]
      ring
    · rintro ⟨b, rfl⟩
      exact (map_mul (phiE p e he) (AdjoinRoot.root (Pe p e)) b).trans (by rw [phiE, AdjoinRoot.lift_root, zero_mul])
  u := (1 : Te p e)
  u_inv := (1 : Te p e)
  u_mul_inv := mul_one (1 : Te p e)
  eisenstein := by
    refine (ofCR_ns (Te p e) p 1).trans (Eq.trans ?_ (congrArg (fun z => (1 : Te p e) * z) (ofCR_pow (Te p e) e _).symm))
    show p • (1 : Te p e) = 1 * AdjoinRoot.root (Pe p e) ^ e
    rw [root_pow, one_mul, nsmul_eq_mul, mul_one]
    simp

end RAM

def DA {p : Nat} {hp : p ≥ 2} {e : Nat} (A : RamifiedExtRing p hp e) : RD A.A A.pi p hp :=
  ⟨A.res, A.res_one, A.res_add, A.res_mul, A.res_surj, A.ker_res, A.pi_nzd⟩
def DR {p : Nat} {hp : p ≥ 2} (R : EqualCharParamRing p hp) : RD R.R R.t p hp :=
  ⟨R.res, R.res_one, R.res_add, R.res_mul, R.res_surj, R.ker_res, R.t_nzd⟩

end OMA.P_mo_387484

open OMA.P_mo_387484

theorem OMA.solution : type_of% @OMA.S_mo_387484.main := by
  intro p hp Fp
  haveI : NeZero p := ⟨by have := hp.1; omega⟩
  have hZ : ∀ MZ, IsModPKoszul p (kE intRing (Int.ofNat p)) MZ →
      IsCohom0Ring MZ (prodRing (fpRing p hp.1) (fpRing p hp.1)) :=
    fun MZ hk => coneZ (DZ p hp.1) (zhP p) (KD.of hk)
  refine ⟨kE intRing (Int.ofNat p), kE_isK _ _, kE_H0 (DZ p hp.1), kE_H1 (DZ p hp.1), kE_Hn (DZ p hp.1),
    kE_cent (DZ p hp.1), fun A => ⟨cone A p, cone_kos A p⟩, part2 p, hZ, ?_, ?_, ?_⟩
  · intro B htor H0 H1
    exact ⟨fun MB hk => Bcone B htor H0 H1 MB hk, notEq hp _ _ hZ (fun MB hk => Bcone B htor H0 H1 MB hk)⟩
  · let R := polyECR p hp.1
    haveI : CRO R.R := ⟨R.mul_comm⟩
    have hB : ∀ MB, IsModPKoszul p (kE R.R R.t) MB → IsCohom0Ring MB (dualNumRing (fpRing p hp.1)) :=
      fun MB hk => Bcone (kE R.R R.t) (kE_tor p R.char_p) (kE_H0 (DR R)) (kE_H1 (DR R)) MB hk
    exact ⟨R, kE R.R R.t, kE_isK _ _, kE_H0 (DR R), kE_H1 (DR R), kE_Hn (DR R), notEq hp _ _ hZ hB⟩
  · intro e he
    refine ⟨⟨ramRing p e hp.1 he⟩, fun A => ?_⟩
    haveI : CRO A.A := ⟨A.mul_comm⟩
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
    have hP : ∀ s : A.A.carrier, p • s = A.pi * ((A.u * A.pi ^ (k + 1)) * s) := by
      intro s
      have h1 : p • (1 : A.A.carrier) = A.u * A.pi ^ (k + 2) := A.eisenstein
      rw [← smul_one_mul, h1]; ring
    have hA : ∀ MA, IsModPKoszul p (kE A.A A.pi) MA → IsCohom0Ring MA (dualNumRing (fpRing p hp.1)) :=
      fun MA hk => coneRam (DA A) (A.u * A.pi ^ (k + 1)) (A.u * A.pi ^ k) (by ring) hP (KD.of hk)
    exact ⟨kE A.A A.pi, kE_isK _ _, kE_H0 (DA A), kE_H1 (DA A), kE_Hn (DA A), hA, notEq hp _ _ hZ hA⟩
