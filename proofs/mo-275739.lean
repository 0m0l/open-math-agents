import OMAStatements.S_mo_275739
import Mathlib

open OMA.S_mo_275739

namespace OMA.P_mo_275739

instance (R : QCRing) : CommRing R.R := by
  letI : Zero R.R := ⟨R.zero⟩
  letI : One R.R := ⟨R.one⟩
  letI : Add R.R := ⟨R.add⟩
  letI : Neg R.R := ⟨R.neg⟩
  letI : Mul R.R := ⟨R.mul⟩
  exact CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a))
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

@[simp] lemma z (R : QCRing) : R.zero = (0 : R.R) := rfl
@[simp] lemma o (R : QCRing) : R.one = (1 : R.R) := rfl
@[simp] lemma a (R : QCRing) (x y : R.R) : R.add x y = x + y := rfl
@[simp] lemma n (R : QCRing) (x : R.R) : R.neg x = -x := rfl
@[simp] lemma m (R : QCRing) (x y : R.R) : R.mul x y = x * y := rfl
@[simp] lemma sub (R : QCRing) (x y : R.R) : qSub R x y = x - y := rfl
@[simp] lemma dv (R : QCRing) (x : R.R) (k : Nat) : qDiv R x k = R.invNat k * x := rfl
@[simp] lemma sm (R : QCRing) (k : Nat) (x : R.R) :
    natSmul (0 : R.R) R.add k x = (k : R.R) * x := by
  induction k with
  | zero => simp [natSmul]
  | succ k ih => simp [natSmul, ih, Nat.cast_succ, add_mul]
@[simp] lemma qn (R : QCRing) (k : Nat) : qNat R k = (k : R.R) := by simp [qNat]
lemma inv (R : QCRing) (k : Nat) (hk : k ≠ 0) : (k : R.R) * R.invNat k = 1 := by
  simpa using R.natSmul_invNat k hk

lemma cancelInv (R : QCRing) (k : Nat) (hk : k ≠ 0) (x y : R.R)
    (h : (k : R.R) * x = (k : R.R) * y) : x = y := by
  have hh := congrArg ((· * R.invNat k)) h
  change ((k : R.R) * x) * R.invNat k = ((k : R.R) * y) * R.invNat k at hh
  simpa [mul_comm (k : R.R) x, mul_comm (k : R.R) y, mul_assoc, inv R k hk] using hh

lemma invScale (R : QCRing) (k d c : Nat) (hk : k ≠ 0) (hd : d ≠ 0)
    (h : k * c = d) : R.invNat k = (c : R.R) * R.invNat d := by
  apply cancelInv R k hk
  rw [inv R k hk, ← mul_assoc, ← Nat.cast_mul, h, inv R d hd]

lemma invProd (R : QCRing) (k j : Nat) (hk : k ≠ 0) (hj : j ≠ 0) :
    R.invNat k * R.invNat j = R.invNat (k * j) := by
  apply cancelInv R (k * j) (Nat.mul_ne_zero hk hj)
  rw [inv R _ (Nat.mul_ne_zero hk hj), Nat.cast_mul]
  rw [mul_mul_mul_comm, inv R k hk, inv R j hj, one_mul]

lemma c0 (R : QCRing) (ch : Nat → R.R) : chernFromCh R ch 0 = 1 := rfl
lemma c1 (R : QCRing) (ch : Nat → R.R) : chernFromCh R ch 1 = ch 1 := by
  have hi := inv R 1 (by decide)
  simp at hi
  simp [chernFromCh, chernTable, newtonSumLoop, altSign, natFact, hi]
lemma c2 (R : QCRing) (ch : Nat → R.R) :
    chernFromCh R ch 2 = R.invNat 2 * (ch 1 * ch 1) - ch 2 := by
  have h := c1 R ch
  simp only [chernFromCh, chernTable, beq_self_eq_true, if_true] at h
  simp [chernFromCh, chernTable, newtonSumLoop, altSign, natFact] at h ⊢
  rw [h]
  have hi := inv R 2 (by decide)
  norm_num at hi
  linear_combination -(ch 2) * hi
lemma c3 (R : QCRing) (ch : Nat → R.R) :
    chernFromCh R ch 3 = R.invNat 6 * (ch 1 * ch 1 * ch 1) - ch 1 * ch 2 + 2 * ch 3 := by
  have h1 := c1 R ch
  have h2 := c2 R ch
  simp [chernFromCh, chernTable, newtonSumLoop, altSign, natFact] at h1 h2 ⊢
  rw [h2, h1]
  have hi := inv R 3 (by decide)
  have hp := invProd R 3 2 (by decide) (by decide)
  norm_num at hi hp
  linear_combination (ch 1)^3 * hp + (-(ch 1 * ch 2) + 2 * ch 3) * hi

lemma part1 : Part1ChernNewtonAndAdditivityObstruction := by
  refine ⟨fun R ch => ⟨rfl, c1 R ch, by simpa using c2 R ch, by simpa using c3 R ch⟩, ?_, ?_⟩
  · intro R x y
    refine ⟨by simp [c1, chAdd], ?_, ?_⟩
    · simp [c1, c2, chAdd]
      have h := inv R 2 (by decide)
      norm_num at h
      linear_combination (x 1 * y 1) * h
    · simp [c1, c2, c3, chAdd]
      have h := invScale R 2 6 3 (by decide) (by decide) (by decide)
      norm_num at h
      linear_combination -(x 1 * y 1 * (x 1 + y 1)) * h
  · refine ⟨fun _ => 1, fun _ => 1, ?_⟩
    intro h
    have hh := congrArg Rat.num h
    revert hh
    decide +kernel

lemma genera (R : QCRing) (p s q t : R.R) :
    aHat1 R (R.add p q) = R.add (aHat1 R p) (aHat1 R q) ∧
    aHat2 R (R.add p q) (R.add (R.add s (R.mul p q)) t) =
      R.add (R.add (aHat2 R p s) (R.mul (aHat1 R p) (aHat1 R q))) (aHat2 R q t) ∧
    lGenus1 R (R.add p q) = R.add (lGenus1 R p) (lGenus1 R q) ∧
    lGenus2 R (R.add p q) (R.add (R.add s (R.mul p q)) t) =
      R.add (R.add (lGenus2 R p s) (R.mul (lGenus1 R p) (lGenus1 R q))) (lGenus2 R q t) := by
  simp only [aHat1, aHat2, lGenus1, lGenus2, a, n, m, dv, sub, qn, Nat.cast_ofNat]
  refine ⟨by ring, ?_, by ring, ?_⟩
  · have h := invProd R 24 24 (by decide) (by decide)
    change _ = R.invNat 576 at h
    have hh := h.trans (invScale R 576 5760 10 (by decide) (by decide) (by decide))
    norm_num at hh
    linear_combination -(p*q) * hh
  · have h := invProd R 3 3 (by decide) (by decide)
    change _ = R.invNat 9 at h
    have hh := h.trans (invScale R 9 45 5 (by decide) (by decide) (by decide))
    norm_num at hh
    linear_combination -(p*q) * hh

lemma transMul (Ω : EvenOddCDGA) (x y u v : Ω.Even.R) (η ξ : Ω.Odd)
    (hy : IsClosedEven Ω y) (hu : IsClosedEven Ω u)
    (hη : IsTransgressed Ω x y η) (hξ : IsTransgressed Ω u v ξ) :
    IsTransgressed Ω (Ω.Even.mul x u) (Ω.Even.mul y v)
      (Ω.oddAdd (Ω.smul u η) (Ω.smul y ξ)) := by
  unfold IsTransgressed at hη hξ ⊢
  rw [Ω.dOdd_add, Ω.dOdd_smul_closed _ _ hu, Ω.dOdd_smul_closed _ _ hy, ← hη, ← hξ]
  simp only [sub, a, m]
  ring

def Good (Ω : EvenOddCDGA) (x y : Ω.Even.R) : Prop :=
  IsClosedEven Ω x ∧ IsClosedEven Ω y ∧ ∃ η, IsTransgressed Ω x y η

lemma Good.refl (Ω : EvenOddCDGA) (x : Ω.Even.R) (hx : IsClosedEven Ω x) : Good Ω x x :=
  ⟨hx, hx, Ω.oddZero, by simp [IsTransgressed, Ω.dOdd_zero]⟩

lemma Good.add {Ω : EvenOddCDGA} {x y u v : Ω.Even.R}
    (h : Good Ω x y) (g : Good Ω u v) : Good Ω (Ω.Even.add x u) (Ω.Even.add y v) := by
  obtain ⟨hx, hy, η, hη⟩ := h
  obtain ⟨hu, hv, ξ, hξ⟩ := g
  unfold IsClosedEven at hx hy hu hv
  unfold IsTransgressed at hη hξ
  refine ⟨?_, ?_, Ω.oddAdd η ξ, ?_⟩
  · simp only [IsClosedEven, Ω.dEven_add, hx, hu, Ω.oddZero_add]
  · simp only [IsClosedEven, Ω.dEven_add, hy, hv, Ω.oddZero_add]
  · simp only [IsTransgressed, Ω.dOdd_add, ← hη, ← hξ, sub, a]
    ring

lemma Good.neg {Ω : EvenOddCDGA} {x y : Ω.Even.R} (h : Good Ω x y) :
    Good Ω (Ω.Even.neg x) (Ω.Even.neg y) := by
  obtain ⟨hx, hy, η, hη⟩ := h
  unfold IsClosedEven at hx hy
  unfold IsTransgressed at hη
  have hz : Ω.oddNeg Ω.oddZero = Ω.oddZero := by
    simpa only [Ω.oddZero_add] using Ω.oddAdd_neg Ω.oddZero
  refine ⟨?_, ?_, Ω.oddNeg η, ?_⟩
  · simp only [IsClosedEven, Ω.dEven_neg, hx, hz]
  · simp only [IsClosedEven, Ω.dEven_neg, hy, hz]
  · simp only [IsTransgressed, Ω.dOdd_neg, ← hη, sub, n]
    ring

lemma Good.mul {Ω : EvenOddCDGA} {x y u v : Ω.Even.R}
    (h : Good Ω x y) (g : Good Ω u v) : Good Ω (Ω.Even.mul x u) (Ω.Even.mul y v) := by
  obtain ⟨hx, hy, η, hη⟩ := h
  obtain ⟨hu, hv, ξ, hξ⟩ := g
  unfold IsClosedEven at hx hy hu hv
  refine ⟨?_, ?_, _, transMul Ω x y u v η ξ hy hu hη hξ⟩
  · simp only [IsClosedEven, Ω.dEven_mul, hx, hu, Ω.smul_zero, Ω.oddZero_add]
  · simp only [IsClosedEven, Ω.dEven_mul, hy, hv, Ω.smul_zero, Ω.oddZero_add]

lemma goodZero (Ω : EvenOddCDGA) : Good Ω Ω.Even.zero Ω.Even.zero :=
  Good.refl Ω _ Ω.dEven_zero

lemma goodSmul {Ω : EvenOddCDGA} {x y : Ω.Even.R} (h : Good Ω x y) (k : Nat) :
    Good Ω (natSmul Ω.Even.zero Ω.Even.add k x) (natSmul Ω.Even.zero Ω.Even.add k y) := by
  induction k with
  | zero => exact goodZero Ω
  | succ k ih => exact ih.add h

lemma goodLoop {Ω : EvenOddCDGA} {x y c e : Nat → Ω.Even.R}
    (hc : ∀ j, Good Ω (c j) (e j)) (hch : ∀ j, 1 ≤ j → Good Ω (x j) (y j))
    (k l : Nat) : Good Ω (newtonSumLoop Ω.Even c x k l) (newtonSumLoop Ω.Even e y k l) := by
  induction l with
  | zero => exact goodZero Ω
  | succ l ih =>
    have h := (hc (k-l)).mul (goodSmul (hch (l+1) (by omega)) (natFact (l+1)))
    simp only [newtonSumLoop, altSign]
    split <;> exact ih.add (by first | exact h | exact h.neg)

lemma goodTable {Ω : EvenOddCDGA} {x y : Nat → Ω.Even.R}
    (h : ∀ j, 1 ≤ j → Good Ω (x j) (y j)) (k : Nat) :
    ∀ l, Good Ω (chernTable Ω.Even x k l) (chernTable Ω.Even y k l) := by
  induction k with
  | zero => exact fun _ => Good.refl Ω _ Ω.dEven_one
  | succ k ih =>
    intro l
    simp only [chernTable]
    split
    · exact (Good.refl Ω _ (Ω.dEven_invNat (k+1))).mul (goodLoop ih h k (k+1))
    · exact ih l

lemma part2 : Part2LocalIndexChernTransgression := by
  refine ⟨transMul, ?_⟩
  intro Ω x y η hx hy hη
  have hg : ∀ k, ∃ ζ, IsTransgressed Ω (chernFromCh Ω.Even x k) (chernFromCh Ω.Even y k) ζ :=
    fun k => (goodTable (fun j hj => ⟨hx j, hy j, η j, hη j hj⟩) k k).2.2
  choose θ hθ using hg
  refine ⟨θ, hθ, by simpa only [c1] using hη 1 (by decide), ?_⟩
  unfold IsClosedEven at hx hy
  have hc : IsClosedEven Ω (qDiv Ω.Even (Ω.Even.add (x 1) (y 1)) 2) := by
    simp only [IsClosedEven, qDiv, Ω.dEven_mul, Ω.dEven_add, hx, hy,
      Ω.dEven_invNat, Ω.smul_zero, Ω.oddZero_add]
  have ha := hη 1 (by decide)
  have hb := hη 2 (by decide)
  change qSub Ω.Even (x 1) (y 1) = Ω.dOdd (η 1) at ha
  change qSub Ω.Even (x 2) (y 2) = Ω.dOdd (η 2) at hb
  rw [IsTransgressed, Ω.dOdd_add, Ω.dOdd_smul_closed _ _ hc, Ω.dOdd_neg, ← ha, ← hb]
  simp only [c2, sub, a, n, m, dv]
  ring

lemma twist (R : QCRing) (x : R.R) :
    R.add (aHat1 R (R.mul (qNat R 4) x)) (qDiv R x 2) = lGenus1 R x ∧
    R.add (R.add (aHat2 R (R.mul (qNat R 4) x) R.zero)
             (R.mul (aHat1 R (R.mul (qNat R 4) x)) (qDiv R x 2)))
      (qDiv R (R.mul x x) 24) = lGenus2 R x R.zero := by
  simp only [aHat1, aHat2, lGenus1, lGenus2, a, n, m, z, dv, sub, qn, Nat.cast_ofNat]
  constructor
  · rw [invScale R 2 24 12 (by decide) (by decide) (by decide),
        invScale R 3 24 8 (by decide) (by decide) (by decide)]
    push_cast
    ring
  · have hp := invProd R 24 2 (by decide) (by decide)
    change _ = R.invNat 48 at hp
    have h := hp.trans (invScale R 48 5760 120 (by decide) (by decide) (by decide))
    have h24 := invScale R 24 5760 240 (by decide) (by decide) (by decide)
    have h45 := invScale R 45 5760 128 (by decide) (by decide) (by decide)
    norm_num at h h24 h45
    linear_combination x^2 * (-4 * h + h24 + h45)

lemma zeroLoop (R : QCRing) (x c : Nat → R.R) (hx : ∀ j, 1 ≤ j → x j = R.zero)
    (k l : Nat) : newtonSumLoop R c x k l = R.zero := by
  induction l with
  | zero => rfl
  | succ l ih => simp [newtonSumLoop, ih, hx (l+1) (by omega), altSign]

lemma zeroCh (R : QCRing) (x : Nat → R.R) (hx : ∀ j, 1 ≤ j → x j = R.zero)
    (k : Nat) (hk : 1 ≤ k) : chernFromCh R x k = R.zero := by
  cases k with
  | zero => omega
  | succ k => simp [chernFromCh, chernTable, zeroLoop R x _ hx]

lemma part3 : Part3DiracGeneraAndOtherOperators := by
  refine ⟨genera, twist, ?_⟩
  intro Ω x y η hx hy hη
  refine ⟨zeroCh Ω.Even x hx, ?_⟩
  have ht : ∀ k, 1 ≤ k → IsTransgressed Ω Ω.Even.zero (y k) (η k) :=
    fun k hk => hx k hk ▸ hη k hk
  obtain ⟨θ, hθ, _, _⟩ :=
    part2.2 Ω (fun _ => Ω.Even.zero) y η (fun _ => Ω.dEven_zero) hy ht
  refine ⟨fun k => Ω.oddNeg (θ k), fun k hk => ?_⟩
  have hh := hθ k
  have hz := zeroCh Ω.Even (fun _ => Ω.Even.zero) (fun _ _ => rfl) k hk
  rw [IsTransgressed, hz] at hh
  rw [Ω.dOdd_neg, ← hh]
  simp

def eC (q : Rat) : TruncEven := ⟨q,q,q,q⟩
def eA (x y : TruncEven) : TruncEven := ⟨x.c0+y.c0,x.c1+y.c1,x.c2+y.c2,x.c3+y.c3⟩
def eN (x : TruncEven) : TruncEven := ⟨-x.c0,-x.c1,-x.c2,-x.c3⟩
def eM (x y : TruncEven) : TruncEven := ⟨x.c0*y.c0,x.c1*y.c1,x.c2*y.c2,x.c3*y.c3⟩

lemma eS (k : Nat) (x : TruncEven) : natSmul (eC 0) eA k x = eM (eC k) x := by
  induction k with
  | zero => simp [natSmul, eC, eM]
  | succ k ih =>
    rw [natSmul, ih]
    simp [eA, eC, eM, Nat.cast_succ, add_mul]

def concreteEven : QCRing where
  R := TruncEven
  zero := eC 0
  one := eC 1
  add := eA
  neg := eN
  mul := eM
  invNat k := eC ((k : Rat)⁻¹)
  add_assoc := by intros; simp [eA, add_assoc]
  add_comm := by intros; simp [eA, add_comm]
  zero_add := by intro x; cases x; simp [eA, eC]
  add_neg := by intros; simp [eA, eN, eC]
  mul_assoc := by intros; simp [eM, mul_assoc]
  mul_comm := by intros; simp [eM, mul_comm]
  one_mul := by intro x; cases x; simp [eM, eC]
  left_distrib := by intros; simp [eA, eM, mul_add]
  natSmul_invNat := by
    intro k hk
    rw [eS]
    have h : (k : Rat) ≠ 0 := by exact_mod_cast hk
    simp [eC, eM, h]

def concrete : EvenOddCDGA where
  Even := concreteEven
  Odd := TruncOdd
  oddZero := ⟨0,0,0⟩
  oddAdd x y := ⟨x.u1+y.u1,x.u2+y.u2,x.u3+y.u3⟩
  oddNeg x := ⟨-x.u1,-x.u2,-x.u3⟩
  smul x y := ⟨x.c1*y.u1,x.c2*y.u2,x.c3*y.u3⟩
  dEven _ := ⟨0,0,0⟩
  dOdd x := ⟨0,x.u1,x.u2,x.u3⟩
  oddAdd_assoc := by intros; simp [add_assoc]
  oddAdd_comm := by intros; simp [add_comm]
  oddZero_add := by intro x; cases x; simp
  oddAdd_neg := by intros; simp
  smul_zero := by intros; simp
  dOdd_zero := rfl
  dOdd_add := by intros; simp only [concreteEven, eA, zero_add]
  dOdd_neg := by intros; simp only [concreteEven, eN, neg_zero]
  dOdd_dEven := by intros; rfl
  dEven_dOdd := by intros; rfl
  dEven_zero := rfl
  dEven_one := rfl
  dEven_invNat := by intros; rfl
  dEven_add := by intros; simp
  dEven_neg := by intros; rfl
  dEven_mul := by intros; simp
  dOdd_smul_closed := by intros; simp [concreteEven, eM]

def cx (_ : Nat) : concrete.Even.R := ⟨0,1,0,0⟩
def cy (_ : Nat) : concrete.Even.R := ⟨0,0,0,0⟩
def ce (_ : Nat) : concrete.Odd := ⟨1,0,0⟩

lemma part4 : Part4ConcreteInstantiation := by
  have hx : ∀ k, IsClosedEven concrete (cx k) := fun _ => rfl
  have hy : ∀ k, IsClosedEven concrete (cy k) := fun _ => rfl
  have he : ∀ k, 1 ≤ k → IsTransgressed concrete (cx k) (cy k) (ce k) := by
    intros
    simp only [IsTransgressed, qSub, concrete, concreteEven, cx, cy, ce, eA, eN, neg_zero, add_zero]
  obtain ⟨θ, hθ, _, _⟩ := part2.2 concrete cx cy ce hx hy he
  refine ⟨concrete, rfl, rfl, cx, cy, ce, θ, hx, hy, he, hθ, ?_, ?_, ?_⟩
  all_goals
    intro h
    have hh := congrArg TruncEven.c1 h
    revert hh
    decide +kernel

end OMA.P_mo_275739

open OMA.P_mo_275739

theorem OMA.solution : type_of% @OMA.S_mo_275739.main :=
  ⟨part1, part2, part3, part4⟩
