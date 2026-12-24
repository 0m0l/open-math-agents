import OMAStatements.S_mo_408992
import Mathlib

open OMA.S_mo_408992
namespace Help408
noncomputable section
section
variable {R : Type} [CommRing R] (A : PoissonAlg R)
local instance : Zero A.carrier := ⟨A.zero⟩
local instance : Add A.carrier := ⟨A.add⟩
local instance : Neg A.carrier := ⟨A.neg⟩
local instance (A : PoissonAlg R) : AddCommGroup A.carrier where
  add := A.add
  neg := A.neg
  zero := A.zero
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel a := (A.add_comm _ _).trans (A.add_neg_cancel a)
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma ad (x y : A.carrier) : A.add x y = x + y := rfl
lemma ng (x : A.carrier) : A.neg x = -x := rfl
lemma zz : A.zero = 0 := rfl

lemma minus {B : Type} [AddCommGroup B] (f : A.carrier → B)
    (h : ∀ x y, f (A.add x y) = f x + f y) (x) : f (A.neg x) = -f x := by
  have hz := h A.zero A.zero
  rw [A.zero_add] at hz
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm, ← h, A.add_neg_cancel]
  exact add_left_cancel (show f A.zero + f A.zero = f A.zero + 0 by rw [← hz, add_zero])

lemma ar (x y z) : A.bracket x (A.add y z) =
    A.add (A.bracket x y) (A.bracket x z) := by
  rw [A.bracket_skew, A.bracket_add_left, A.bracket_skew x y, A.bracket_skew x z]
  simp [ad, ng, add_comm]

lemma sr (r x y) : A.bracket x (A.smul r y) = A.smul r (A.bracket x y) := by
  rw [A.bracket_skew, A.bracket_smul_left, ng, A.bracket_skew x y, minus A (A.smul r) (A.smul_add r), neg_neg]

lemma mr (x y z) : A.mul (A.add x y) z = A.add (A.mul x z) (A.mul y z) := by
  rw [A.mul_comm, A.left_distrib, A.mul_comm z, A.mul_comm z y]

lemma ms (r x y) : A.mul x (A.smul r y) = A.smul r (A.mul x y) := by
  rw [A.mul_comm, A.smul_mul_assoc, A.mul_comm]

lemma unitB (x) : A.bracket x A.one = A.zero := by
  have h := A.bracket_leibniz x A.one A.one
  rw [A.one_mul, A.mul_one, A.one_mul] at h
  exact add_left_cancel (show A.bracket x A.one + A.bracket x A.one =
    A.bracket x A.one + A.zero by rw [← ad, ← h, ← ad, A.add_zero])

lemma bu (x) : A.bracket A.one x = A.zero := by
  rw [A.bracket_skew, unitB, ng, zz, neg_zero]

lemma unitD {D} (h : IsAssocDer A D) : D A.one = A.zero := by
  have e := h.2 A.one A.one
  rw [A.one_mul, A.mul_one, A.one_mul] at e
  exact add_left_cancel (show D A.one + D A.one = D A.one + A.zero by
    rw [← ad, ← e, ← ad, A.add_zero])

lemma commL {D E} (h : IsRLinear A D) (k : IsRLinear A E) :
    IsRLinear A (commDer A D E) := by
  constructor
  · intro x y
    simp only [commDer, h.1, k.1]
    simp only [ad, ng]
    abel
  · intro r x
    simp only [commDer, h.2, k.2, A.smul_add, minus A _ (A.smul_add r)]
    rfl

lemma commB (b : A.carrier → A.carrier → A.carrier)
    (l : ∀ x y z, b (A.add x y) z = A.add (b x z) (b y z))
    (r : ∀ x y z, b x (A.add y z) = A.add (b x y) (b x z))
    {D E} (h : IsRLinear A D) (k : IsRLinear A E)
    (u : ∀ x y, D (b x y) = A.add (b (D x) y) (b x (D y)))
    (v : ∀ x y, E (b x y) = A.add (b (E x) y) (b x (E y))) (x y) :
    commDer A D E (b x y) = A.add (b (commDer A D E x) y) (b x (commDer A D E y)) := by
  have n (a c) : b (A.neg a) c = -(b a c) :=
    minus A (fun t => b t c) (fun i j => l i j c) a
  simp only [commDer, u, v, h.1, k.1, l, r, n, minus A _ (r x)]
  simp only [ad, ng]
  abel

lemma lieC {D E} (h : IsLieDer A D) (k : IsLieDer A E) : IsLieDer A (commDer A D E) :=
  ⟨commL A h.1 k.1, commB A _ A.bracket_add_left (ar A) h.1 k.1 h.2 k.2⟩

lemma ham (x) : IsPoisDer A (hamDer A x) := by
  have h : IsRLinear A (hamDer A x) := ⟨ar A x, fun r => sr A r x⟩
  refine ⟨⟨h, A.bracket_leibniz x⟩, h, ?_⟩
  intro y z
  have e := A.bracket_jacobi x y z
  rw [A.bracket_skew x z, minus A _ (ar A y), A.bracket_skew (A.bracket x y) z] at e
  simp only [ad, ng, zz] at e
  simp only [hamDer, ad]
  exact sub_eq_zero.mp (by convert e using 1; abel)

lemma preserve {D x} (h : IsLieDer A D) (k : IsPoissonCentral A x) :
    IsPoissonCentral A (D x) := by
  intro y
  have e := h.2 x y
  rw [k, k, A.add_zero, ← A.zero_smul A.one, h.1.2, A.zero_smul] at e
  exact e.symm

lemma diff {D E} (h : IsLieDer A D) (k : IsLieDer A E) (c : R) :
    IsLieDer A (fun x => A.add (D x) (A.neg (A.smul c (E x)))) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y
    simp only [h.1.1, k.1.1, A.smul_add]
    simp only [ad, ng]
    abel
  · intro r x
    dsimp only; rw [h.1.2, k.1.2, A.smul_add, minus A _ (A.smul_add r), ← A.mul_smul,
      ← A.mul_smul, mul_comm c, ng]
  · intro x y
    have n (a) : A.bracket (A.neg a) y = -A.bracket a y :=
      minus A (fun t => A.bracket t y) (fun i j => A.bracket_add_left i j y) a
    simp only [h.2, k.2, A.smul_add, A.bracket_add_left, ar, n, minus A _ (ar A x),
      A.bracket_smul_left, sr]
    simp only [ad, ng]
    abel

lemma plusL {D E} (h : IsRLinear A D) (k : IsRLinear A E) :
    IsRLinear A (fun x => A.add (D x) (E x)) := by
  constructor
  · intro x y
    dsimp only; rw [h.1, k.1]
    simp only [ad]
    abel
  · intro r x
    dsimp only; rw [h.2, k.2, A.smul_add]

lemma scalar (c : R) : IsRLinear A (A.smul c) :=
  ⟨A.smul_add c, fun r x => by rw [← A.mul_smul, ← A.mul_smul, mul_comm]⟩

lemma func {f} (h : IsRFunctional A f) : IsRLinear A (fun x => A.smul (f x) A.one) :=
  ⟨fun x y => by dsimp only; rw [h.1, A.add_smul], fun r x => by dsimp only; rw [h.2, A.mul_smul]⟩

lemma sz (r) : A.smul r A.zero = A.zero := by
  rw [← A.zero_smul A.one, ← A.mul_smul, mul_zero, A.zero_smul]

lemma traceL {f} (h : IsRFunctional A f) :
    IsLieDer A (fun x => A.smul (f x) A.one) ↔
      ∀ x y, A.smul (f (A.bracket x y)) A.one = A.zero := by
  simp only [IsLieDer, func A h, true_and, A.bracket_smul_left, sr, bu, unitB, sz, A.zero_add]

lemma defect {c X} (h : IsConformalPoisDer A c X) (x y) :
    leibnizDefect A (fun u => A.add (X u) (A.smul c u)) x y =
      A.neg (A.smul c (A.mul x y)) := by
  simp only [leibnizDefect, h.1.2, mr, A.left_distrib, A.smul_mul_assoc, ms]
  simp only [ad, ng]
  abel

lemma conf {c X} (h : IsConformalPoisDer A c X) :
    IsLieDer A (fun x => A.add (X x) (A.smul c x)) := by
  refine ⟨plusL A h.1.1 (scalar A c), fun x y => ?_⟩
  simp only [h.2, A.bracket_add_left, ar, A.bracket_smul_left, sr]
  simp only [ad]
  abel

lemma iffA {c X} (h : IsConformalPoisDer A c X) :
    IsAssocDer A (fun x => A.add (X x) (A.smul c x)) ↔ A.smul c A.one = A.zero := by
  constructor
  · intro k
    have e := unitD A k
    simpa only [unitD A h.1, A.zero_add] using e
  · intro k
    have e (x) : A.smul c x = A.zero := by
      rw [← A.one_mul x, ← A.smul_mul_assoc, k, ← A.zero_smul A.one,
        A.smul_mul_assoc, A.zero_smul, A.zero_smul]
    simpa only [e, A.add_zero] using (show IsAssocDer A X from h.1)

lemma both {c X f} (h : IsConformalPoisDer A c X) (k : IsRFunctional A f)
    (t : ∀ x y, f (A.bracket x y) = 0) :
    IsLieDer A (fun x => A.add (A.add (X x) (A.smul c x)) (A.smul (f x) A.one)) := by
  have g := conf A h
  refine ⟨plusL A g.1 (func A k), fun x y => ?_⟩
  dsimp only
  rw [t, A.zero_smul, A.add_zero, A.bracket_add_left, ar A _ (A.add (X y) _),
    A.bracket_smul_left, bu, sz, A.add_zero, sr A (f y), unitB, sz, A.add_zero]
  exact g.2 x y
end

section
variable {S : Type} [CommRing S] (d e : S →+ S)
def br (x y : S) := d x * e y - e x * d y

set_option maxHeartbeats 1000000 in
def model (hd : ∀ x y, d (x * y) = d x * y + x * d y)
    (he : ∀ x y, e (x * y) = e x * y + x * e y)
    (hc : ∀ x, d (e x) = e (d x)) : PoissonAlg ℤ where
  carrier := S
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  smul := (· • ·)
  bracket := br d e
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_neg_cancel := add_neg_cancel
  add_comm := add_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_comm := mul_comm
  left_distrib := mul_add
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul ℤ
  zero_smul := zero_smul ℤ
  smul_mul_assoc := smul_mul_assoc
  bracket_add_left := by intros; simp only [br, map_add]; ring
  bracket_smul_left := by intros; simp only [br, map_zsmul]; simp only [zsmul_eq_mul]; ring
  bracket_skew := by intros; unfold br; ring
  bracket_self := by intros; unfold br; ring
  bracket_jacobi := by intros; simp only [br, map_sub, hd, he, hc]; ring
  bracket_leibniz := by intros; simp only [br, hd, he]; ring
end

lemma extP {f g : Poly2} (h : ∀ i j, f.coeff i j = g.coeff i j) : f = g := by
  cases f
  cases g
  congr
  exact funext fun i => funext (h i)

lemma sums (n) (f : ℕ → ℤ) : sumInt n f = ∑ i ∈ Finset.range n, f i := by
  induction n <;> simp [sumInt, Finset.sum_range_succ, *]

open PowerSeries in
def emb (b : Bool) (f : Poly2) : PowerSeries (PowerSeries ℤ) :=
  mk fun i => mk fun j => if b then f.coeff j i else f.coeff i j

open PowerSeries
lemma inj (b) : Function.Injective (emb b) := by
  intro f g h
  have e (i j : ℕ) := congrArg (fun p : PowerSeries (PowerSeries ℤ) => coeff j (coeff i p)) h
  apply extP
  intro i j
  cases b
  · simpa [emb] using e i j
  · simpa [emb] using e j i

lemma ea (b f g) : emb b (poly2Add f g) = emb b f + emb b g := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  cases b <;> simp [emb, poly2Add]

lemma em (b f g) : emb b (poly2Mul f g) = emb b f * emb b g := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  cases b <;> simp [emb, poly2Mul, sums, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_comm

lemma eo : emb false (poly2Const 1) = 1 := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  by_cases h : i = 0 <;> simp [emb, poly2Const, coeff_one, h]

instance : Zero Poly2 := ⟨poly2Const 0⟩
instance : One Poly2 := ⟨poly2Const 1⟩
instance : Add Poly2 := ⟨poly2Add⟩
instance : Mul Poly2 := ⟨poly2Mul⟩
instance : Neg Poly2 := ⟨poly2Neg⟩

instance : CommRing Poly2 := CommRing.ofMinimalAxioms
  (by intros; apply extP; intros; exact add_assoc (_ : ℤ) _ _)
  (fun a => extP fun i j => by
    change (poly2Const 0).coeff i j + a.coeff i j = _
    simp [poly2Const])
  (fun a => extP fun i j => by
    change -a.coeff i j + a.coeff i j = (poly2Const 0).coeff i j
    simp [poly2Const])
  (fun a b c => inj false (by
    change emb false (poly2Mul (poly2Mul a b) c) =
      emb false (poly2Mul a (poly2Mul b c))
    simp only [em, mul_assoc]))
  (fun a b => inj false (by exact (em false a b).trans ((mul_comm _ _).trans (em false b a).symm)))
  (fun a => inj false (by rw [show (1 : Poly2) * a = poly2Mul (poly2Const 1) a from rfl, em, eo, one_mul]))
  (fun a b c => inj false (by
    change emb false (poly2Mul a (poly2Add b c)) =
      emb false (poly2Add (poly2Mul a b) (poly2Mul a c))
    simp only [em, ea, mul_add]))

lemma ed (b : Bool) (x) : emb b ((if b then poly2Dp else poly2Dq) x) =
    derivative _ (emb b x) := by
  apply PowerSeries.ext
  intro i
  rw [coeff_derivative, ← Nat.cast_succ, ← nsmul_eq_mul']
  apply PowerSeries.ext
  intro j
  rw [map_nsmul]
  cases b <;> simp [emb, poly2Dp, poly2Dq]

lemma prod (b : Bool) (x y : Poly2) :
    let d := if b then poly2Dp else poly2Dq
    d (x * y) = d x * y + x * d y := by
  apply inj b
  simp only [show ∀ x y : Poly2, x * y = poly2Mul x y from fun _ _ => rfl,
    show ∀ x y : Poly2, x + y = poly2Add x y from fun _ _ => rfl, ea, em, ed,
    Derivation.leibniz, smul_eq_mul]
  ring

def cf (i j : ℕ) : Poly2 →+ ℤ where
  toFun x := x.coeff i j
  map_zero' := by change (poly2Const 0).coeff i j = 0; simp [poly2Const]
  map_add' _ _ := rfl

lemma ps (r : ℤ) (x : Poly2) : r • x = poly2Smul r x :=
  extP fun i j => (map_zsmul (cf i j) r x).trans (zsmul_eq_mul _ _)

def dq : Poly2 →+ Poly2 where
  toFun := poly2Dq
  map_zero' := extP fun i j => by
    change (poly2Dq (poly2Const 0)).coeff i j = (poly2Const 0).coeff i j
    simp [poly2Dq, poly2Const]
  map_add' x y := extP fun i j => mul_add _ _ _

def dp : Poly2 →+ Poly2 where
  toFun := poly2Dp
  map_zero' := extP fun i j => by
    change (poly2Dp (poly2Const 0)).coeff i j = (poly2Const 0).coeff i j
    simp [poly2Dp, poly2Const]
  map_add' x y := extP fun i j => mul_add _ _ _

lemma qmul (x y) : dq (x * y) = dq x * y + x * dq y := prod false x y
lemma pmul (x y) : dp (x * y) = dp x * y + x * dp y := prod true x y
lemma mixed (x) : dq (dp x) = dp (dq x) := extP fun _ _ => mul_left_comm (_ : ℤ) _ _

def P := model dq dp qmul pmul mixed
lemma qQ : dq poly2Q = 1 := extP fun i j => by
  change (poly2Dq poly2Q).coeff i j = (poly2Const 1).coeff i j
  by_cases h : i = 0 <;> simp [poly2Dq, poly2Q, poly2Const, h]
lemma pQ : dp poly2Q = 0 := extP fun i j => by
  change (poly2Dp poly2Q).coeff i j = (poly2Const 0).coeff i j
  simp [poly2Dp, poly2Q, poly2Const]
lemma pP : dp poly2P = 1 := extP fun i j => by
  change (poly2Dp poly2P).coeff i j = (poly2Const 1).coeff i j
  by_cases h : j = 0 <;> simp [poly2Dp, poly2P, poly2Const, h]
lemma qP : dq poly2P = 0 := extP fun i j => by
  change (poly2Dq poly2P).coeff i j = (poly2Const 0).coeff i j
  simp [poly2Dq, poly2P, poly2Const]

def X (x : Poly2) := -(poly2Q * dq x)

lemma cx : IsConformalPoisDer P 1 X := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · change ∀ x y : Poly2, X (x + y) = X x + X y
    intros; simp [X, mul_add, add_comm]
  · change ∀ (r : ℤ) (x : Poly2), X (r • x) = r • X x
    intros; simp only [X, map_zsmul]; simp only [zsmul_eq_mul]; ring
  · change ∀ x y : Poly2, X (x * y) = X x * y + x * X y
    intros; simp only [X, qmul]; ring
  · change ∀ x y : Poly2, X (br dq dp x y) =
      br dq dp (X x) y + br dq dp x (X y) + (1 : ℤ) • br dq dp x y
    intros
    simp only [X, br, map_sub, map_neg, qmul, pmul, mixed, qQ, pQ, one_smul]
    ring

lemma pc (c : ℤ) : P.smul c P.one = poly2Const c := by
  change c • (1 : Poly2) = _
  rw [ps]
  apply extP
  intro i j
  change c * (poly2Const 1).coeff i j = (poly2Const c).coeff i j
  simp [poly2Const, mul_ite]

lemma center (x : Poly2) : IsPoissonCentral P x ↔ ∃ c, x = poly2Const c := by
  constructor
  · intro h
    have a : br dq dp x poly2P = 0 := h poly2P
    have b : br dq dp x poly2Q = 0 := h poly2Q
    simp [br, qP, pP] at a
    simp [br, qQ, pQ] at b
    refine ⟨x.coeff 0 0, extP ?_⟩
    rintro (_|i) j
    · cases j with
      | zero => rfl
      | succ j =>
        have t := congrArg (cf 0 j) b
        change (poly2Dp x).coeff 0 j = (poly2Const 0).coeff 0 j at t
        simp [poly2Dp, poly2Const] at t ⊢
        exact t.resolve_left (by omega)
    · have t := congrArg (cf i j) a
      change (poly2Dq x).coeff i j = (poly2Const 0).coeff i j at t
      simp [poly2Dq, poly2Const] at t ⊢
      exact t.resolve_left (by omega)
  · rintro ⟨c, rfl⟩ y
    rw [← pc, P.bracket_smul_left, bu, sz]

lemma uniq (D) (h : IsLieDer P D) : ∃! c, D P.one = P.smul c P.one := by
  obtain ⟨c, hc⟩ := (center _).mp (preserve P h (bu P))
  refine ⟨c, hc.trans (pc c).symm, fun r hr => ?_⟩
  simp only [pc] at hr
  exact congrArg (cf 0 0) (hr.symm.trans hc)

lemma nz : P.one ≠ P.zero := fun h => absurd (congrArg (cf 0 0) h) (by exact one_ne_zero (α := ℤ))

def DC : P.carrier → P.carrier := fun x => P.add (X x) (P.smul 1 x)
lemma dc1 : DC P.one = P.one := by
  unfold DC
  rw [unitD P cx.1, P.zero_add, P.one_smul]

lemma decomp (D) (h : IsLieDer P D) :
    ∃! c : ℤ, let F := fun x => P.add (D x) (P.neg (P.smul c (DC x)))
              IsLieDer P F ∧ F P.one = P.zero := by
  obtain ⟨c, e, u⟩ := uniq D h
  refine ⟨c, ⟨diff P h (conf P cx) c, ?_⟩, fun r hr => u r ?_⟩
  · dsimp only
    rw [dc1, e, P.add_neg_cancel]
  · let y : Poly2 := D P.one
    have t := hr.2
    dsimp only at t
    rw [dc1] at t
    change y = r • (1 : Poly2)
    exact sub_eq_zero.mp (show y - r • (1 : Poly2) = (0 : Poly2) from
      by rw [sub_eq_add_neg]; exact t)

abbrev L := AddMonoidAlgebra ℤ (ℤ × ℤ)
def encode : List (ℤ × ℤ × ℤ) → L
  | [] => 0
  | (i,j,c) :: l => AddMonoidAlgebra.single (i,j) c + encode l

lemma enc (l i j) : (encode l).coeff (i,j) = torus2Eval l i j := by
  induction l with
  | nil => simp [encode, torus2Eval]
  | cons a l ih =>
    obtain ⟨m,n,c⟩ := a
    simp [encode, torus2Eval, Finsupp.single_apply, ih]

lemma rel (l k) : encode l = encode k ↔ torus2Rel l k := by
  constructor
  · intro h i j
    rw [← enc, ← enc, h]
  · intro h
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    rintro ⟨i,j⟩
    rw [enc, enc, h i j]

def toL : Torus2 → L := Quot.lift encode (fun l k => (rel l k).mpr)

lemma onto : Function.Surjective toL := by
  intro x
  suffices ∀ f : (ℤ × ℤ) →₀ ℤ, ∃ l, (encode l).coeff = f by
    obtain ⟨l,h⟩ := this x.coeff
    exact ⟨Quot.mk _ l, AddMonoidAlgebra.ext h⟩
  intro f
  induction f using Finsupp.induction with
  | zero => exact ⟨[], rfl⟩
  | single_add a b f _ _ ih =>
    obtain ⟨l,h⟩ := ih
    refine ⟨(a.1,a.2,b) :: l, ?_⟩
    simp [encode, h]

def eqv : Torus2 ≃ L := Equiv.ofBijective toL ⟨by
  intro x y
  induction x using Quot.inductionOn with
  | _ l =>
    induction y using Quot.inductionOn with
    | _ k => exact fun h => Quot.sound ((rel l k).mp h), onto⟩

instance : CommRing Torus2 := eqv.commRing
def E : Torus2 ≃+* L := eqv.ringEquiv
lemma tr (x) : torus2Trace x = (E x).coeff 0 := by
  induction x using Quot.inductionOn with
  | _ l => exact (enc l 0 0).symm

lemma oneT : (1 : Torus2) = torus2Mono 0 0 1 := by
  apply E.injective
  rw [map_one, AddMonoidAlgebra.one_def]
  change _ = AddMonoidAlgebra.single (0,0) 1 + (0 : L)
  rw [add_zero]
  rfl

def T := model (0 : Torus2 →+ Torus2) 0 (by simp) (by simp) (by simp)
lemma tf : IsRFunctional T torus2Trace := by
  constructor
  · change ∀ x y : Torus2, torus2Trace (x + y) = _
    intros; simp [tr]
  · change ∀ (r : ℤ) (x : Torus2), torus2Trace (r • x) = _
    intros; simp only [tr, map_zsmul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

lemma t1 : torus2Trace T.one = 1 := by
  change torus2Trace 1 = 1
  rw [oneT]
  rfl
lemma tb (x y) : torus2Trace (T.bracket x y) = 0 := by
  change torus2Trace (br (0 : Torus2 →+ Torus2) 0 x y) = 0
  simp [br, tr]

lemma tn : T.one ≠ T.zero := by
  change (1 : Torus2) ≠ 0
  intro h
  have k := congrArg E h
  rw [map_one, map_zero] at k
  exact one_ne_zero k

lemma bad (F : T.carrier → T.carrier) (c : ℤ) (h : IsAssocDer T F)
    (w : (fun x => T.smul (torus2Trace x) T.one) = fun x => T.add (F x) (T.smul c x)) :
    False := by
  let G : Torus2 → Torus2 := F
  have e (x : Torus2) : torus2Trace x • (1 : Torus2) = G x + c • x :=
    congrFun w x
  have a := e 1
  have z : G 1 = (0 : Torus2) := unitD T h
  have o : torus2Trace 1 = 1 := t1
  rw [o, one_smul, z, zero_add] at a
  have s (x : Torus2) : c • x = x := by
    calc
      _ = (c • (1 : Torus2)) * x := by rw [smul_mul_assoc, one_mul]
      _ = x := by rw [← a, one_mul]
  let m (i : ℤ) := E.symm (AddMonoidAlgebra.single (i,0) 1)
  have mm : m 1 * m (-1) = 1 := by
    apply E.injective
    simp [m, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def, Prod.mk_add_mk]
    rfl
  have f (i : ℤ) (hi : i ≠ 0) : G (m i) = -m i := by
    have q := e (m i)
    rw [s] at q
    apply eq_neg_of_add_eq_zero_left
    rw [← q]
    simp [m, tr, Prod.ext_iff, hi]
  have k : G (m 1 * m (-1)) = (G (m 1) : Torus2) * m (-1) + m 1 * (G (m (-1)) : Torus2) :=
    h.2 _ _
  rw [mm, z, f 1 one_ne_zero, f (-1) (by decide), neg_mul, mul_neg, mm] at k
  have q := congrArg torus2Trace k
  simp [tr, AddMonoidAlgebra.one_def] at q

end
end Help408

open Help408

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_408992.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ A
    refine ⟨fun _ _ => lieC A, ?_, ham A, ?_, fun _ _ => preserve A⟩
    · intro D E h k
      exact ⟨⟨commL A h.1.1 k.1.1, commB A _ (mr A) A.left_distrib h.1.1 k.1.1
        h.1.2 k.1.2⟩, lieC A h.2 k.2⟩
    · intro D x h
      funext y
      simp only [commDer, hamDer, h.2, A.add_assoc, A.add_neg_cancel, A.add_zero]
  · intro R _ A
    exact ⟨fun _ _ _ => both A, fun _ _ h => ⟨defect A h, iffA A h⟩,
      fun f h => ⟨traceL A h, fun n k => n (unitD A (D := fun x => A.smul (f x) A.one) k)⟩⟩
  · refine ⟨P, rfl, rfl, rfl, fun _ _ => rfl, ps, fun _ _ => rfl, ?_, ?_,
      center, uniq, DC, conf P cx, fun h => nz (dc1.symm.trans (unitD P h)), dc1, decomp⟩
    · change ∀ x y, br dq dp x y = poly2Bracket x y
      intro x y
      unfold br
      rw [sub_eq_add_neg]
      rfl
    · change poly2Bracket poly2Q poly2P = (1 : Poly2)
      change dq poly2Q * dp poly2P + -(dp poly2Q * dq poly2P) = 1
      rw [qQ, pP, pQ, one_mul, zero_mul, neg_zero, add_zero]
  · refine ⟨T, rfl, oneT, tf, t1, tb, (traceL T tf).mpr ?_, ?_, bad⟩
    · intro x y
      rw [tb, T.zero_smul]
    · intro h
      have k := unitD T h
      change T.smul (torus2Trace T.one) T.one = T.zero at k
      rw [t1, T.one_smul] at k
      exact tn k
