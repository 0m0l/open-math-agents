import OMAStatements.S_mo_404499
import Mathlib

open OMA.S_mo_404499

namespace BraidProof

local instance asGroup (G : GroupData) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.mul_left_inv

variable {G : GroupData}

lemma squareMove {d x y : G.Carrier} (h : d * x = y * d) (k : d * y = x * d) :
    d * d * x = x * (d * d) := by
  rw [mul_assoc, h, ← mul_assoc, k, mul_assoc]

lemma triple {x y : G.Carrier} (h : x * y * x = y * x * y) :
    x * y * x * x = y * (x * y * x) ∧
    x * y * x * y = x * (x * y * x) ∧
    (x * y) ^ 3 = (x * y * x) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · nth_rw 1 [h]
    simp only [mul_assoc]
  · rw [mul_assoc (x * y), mul_assoc x y, ← mul_assoc y x y, ← h]
  · rw [pow_succ, sq, sq]
    calc
      _ = (x * y * x) * (y * x * y) := by simp only [mul_assoc]
      _ = _ := by rw [← h]

lemma facts3 (r : B3Rep G) :
    b3FullTwist r = (r.s1 * r.s2 * r.s1) ^ 2 ∧
    b3FullTwist r * r.s1 = r.s1 * b3FullTwist r ∧
    b3FullTwist r * r.s2 = r.s2 * b3FullTwist r := by
  obtain ⟨h, k, e⟩ := triple (x := r.s1) (y := r.s2) r.braid12
  refine ⟨e, ?_⟩
  change b3FullTwist r = _ at e
  rw [e, sq]
  exact ⟨squareMove h k, squareMove k h⟩

def to3 (r : B3CentralRep G) : Orb3Rep G where
  a := r.s1 * r.s2 * r.s1
  b := r.s1 * r.s2
  ha2 := (facts3 r.toB3Rep).1.symm.trans r.twist_one
  hb3 := r.twist_one

lemma recover3 (o : Orb3Rep G) :
    let x := o.b⁻¹ * o.a
    let y := x⁻¹ * o.b
    x * y = o.b ∧ x * y * x = o.a ∧ x * y * x = y * x * y := by
  intro x y
  have h : x * y = o.b := mul_inv_cancel_left _ _
  have k : x * y * x = o.a := by rw [h]; exact mul_inv_cancel_left _ _
  refine ⟨h, k, ?_⟩
  apply mul_left_cancel (a := x)
  rw [k, ← mul_assoc x (y * x), ← mul_assoc x y, mul_assoc (x * y), h]
  have ha : o.a ^ 2 = 1 := o.ha2
  have hb : o.b ^ 3 = 1 := o.hb3
  change o.b⁻¹ * o.a * o.a = _
  rw [mul_assoc, ← sq, ha, mul_one]
  apply mul_left_cancel (a := o.b)
  rw [mul_inv_cancel, ← mul_assoc, ← sq, ← pow_succ, hb]

def of3 (o : Orb3Rep G) : B3CentralRep G where
  s1 := o.b⁻¹ * o.a
  s2 := (o.b⁻¹ * o.a)⁻¹ * o.b
  braid12 := (recover3 o).2.2
  twist_one := (congrArg (fun x => gPow G x 3) (recover3 o).1).trans o.hb3

lemma back3 (r : B3CentralRep G) : of3 (to3 r) = r := by
  have e : (of3 (to3 r)).s1 = r.s1 := inv_mul_cancel_left (r.s1 * r.s2) r.s1
  have f : (of3 (to3 r)).s2 = r.s2 := by
    change (of3 (to3 r)).s1⁻¹ * (r.s1 * r.s2) = _
    rw [e, inv_mul_cancel_left]
  exact congr3rep _ _ e f
  where
    congr3rep (p q : B3CentralRep G) (h : p.s1 = q.s1) (k : p.s2 = q.s2) : p = q := by
      rcases p with ⟨⟨_, _, _⟩, _⟩
      rcases q with ⟨⟨_, _, _⟩, _⟩
      congr 2

lemma forth3 (o : Orb3Rep G) : to3 (of3 o) = o := by
  have e : (to3 (of3 o)).a = o.a := (recover3 o).2.1
  have f : (to3 (of3 o)).b = o.b := (recover3 o).1
  exact eqOrb _ _ e f
  where
    eqOrb (u v : Orb3Rep G) (h : u.a = v.a) (k : u.b = v.b) : u = v := by
      cases u
      cases v
      congr 1

variable {x y z a : G.Carrier}

lemma cube (h : a * x = y * a) (k : a * y = z * a) :
    (a * x) ^ 3 = a * (x * y * z) * a ^ 2 := by
  have t : a * a * x = z * (a * a) := by
    rw [mul_assoc, h, ← mul_assoc, k, mul_assoc]
  rw [pow_succ, sq, sq]
  calc
    _ = a * x * (y * a) * (a * x) := by rw [← h]
    _ = a * x * y * (a * a * x) := by simp only [mul_assoc]
    _ = _ := by rw [t]; simp only [mul_assoc]

lemma commPair (h : a * x = y * a) (k : a * y = z * a)
    (c : a ^ 4 * x = x * a ^ 4) :
    a ^ 2 * (a * x * a * (a * x)) = a * x * a * (a * x) * a ^ 2 ↔
      x * z = z * x := by
  have t : a ^ 2 * x = z * a ^ 2 := by
    rw [sq, mul_assoc, h, ← mul_assoc, k, mul_assoc]
  have u : a ^ 2 * z = x * a ^ 2 := by
    apply mul_right_cancel (b := a ^ 2)
    rw [mul_assoc, ← t, ← mul_assoc, mul_assoc x, ← pow_add, c]
  have e : a * x * a * (a * x) = a * (x * z) * a ^ 2 := by
    calc
      _ = a * x * (a ^ 2 * x) := by rw [sq]; simp only [mul_assoc]
      _ = _ := by rw [t]; simp only [mul_assoc]
  have m : a ^ 2 * a = a * a ^ 2 := by rw [sq, mul_assoc]
  have n : a ^ 2 * (x * z) = z * x * a ^ 2 := by
    rw [← mul_assoc, t, mul_assoc, u, mul_assoc]
  rw [e, ← mul_assoc, ← mul_assoc (a ^ 2), m, mul_assoc a (a ^ 2), n]
  simp only [← mul_assoc, mul_left_inj]
  rw [mul_assoc, mul_assoc a x, mul_right_inj]
  exact eq_comm

lemma shifts (r : B4Rep G) :
    let a := r.s1 * r.s2 * r.s3
    a * r.s1 = r.s2 * a ∧ a * r.s2 = r.s3 * a := by
  let x := r.s1
  let y := r.s2
  let z := r.s3
  have h : x * y * x = y * x * y := r.braid12
  have k : y * z * y = z * y * z := r.braid23
  have c : x * z = z * x := r.comm13
  change x * y * z * x = y * (x * y * z) ∧ x * y * z * y = z * (x * y * z)
  constructor
  · rw [mul_assoc (x * y), ← c, ← mul_assoc, h]
    simp only [mul_assoc]
  · rw [mul_assoc x y z, mul_assoc x, k, ← mul_assoc x (z * y), ← mul_assoc x z, c]
    simp only [mul_assoc]

lemma delta (r : B4Rep G) :
    let d := b4HalfTwist r
    let a := r.s1 * r.s2 * r.s3
    d * r.s1 = r.s3 * d ∧ d * r.s2 = r.s2 * d ∧ d * r.s3 = r.s1 * d ∧
    a ^ 4 = d * d := by
  let x := r.s1
  let y := r.s2
  let z := r.s3
  let a := x * y * z
  let d := a * x * y * x
  have h : a * x = y * a := (shifts r).1
  have k : a * y = z * a := (shifts r).2
  have c : x * z = z * x := r.comm13
  obtain ⟨p, q, _⟩ := triple (x := x) (y := y) r.braid12
  have e : d = a * (x * y * x) := by unfold d; simp only [mul_assoc]
  have dx : d * x = z * d := by
    rw [e, mul_assoc, p, ← mul_assoc, k, mul_assoc]
  have dy : d * y = y * d := by
    rw [e, mul_assoc, q, ← mul_assoc, h, mul_assoc]
  have dz : d * z = a ^ 2 * x := by
    unfold d
    rw [mul_assoc (a * x * y) x z, c, sq]
    unfold a
    simp only [mul_assoc]
  have xd : x * d = a ^ 2 * x := by
    unfold d
    rw [h, mul_assoc y a y, k, sq]
    unfold a
    simp only [mul_assoc]
  refine ⟨dx, dy, dz.trans xd.symm, ?_⟩
  change a ^ 4 = d * d
  apply mul_right_cancel (b := x)
  calc
    _ = a ^ 2 * (a ^ 2 * x) := by rw [← mul_assoc, ← pow_add]
    _ = a ^ 2 * (x * d) := by rw [xd]
    _ = d * d * x := by rw [← mul_assoc, ← dz, mul_assoc, ← dx, ← mul_assoc]

lemma facts4 (r : B4Rep G) :
    let d := b4HalfTwist r
    let a := r.s1 * r.s2 * r.s3
    let b := a * r.s1
    d * r.s1 = r.s3 * d ∧ d * r.s2 = r.s2 * d ∧ d * r.s3 = r.s1 * d ∧
    b4FullTwist r * r.s1 = r.s1 * b4FullTwist r ∧
    b4FullTwist r * r.s2 = r.s2 * b4FullTwist r ∧
    b4FullTwist r * r.s3 = r.s3 * b4FullTwist r ∧
    a ^ 4 = b4FullTwist r ∧ b ^ 3 = b4FullTwist r ∧
    a ^ 2 * (b * a * b) = b * a * b * a ^ 2 := by
  intro d a b
  obtain ⟨p, q, s, e⟩ := delta r
  obtain ⟨h, k⟩ := shifts r
  refine ⟨p, q, s, squareMove p s, squareMove q q, squareMove s p, e, ?_, ?_⟩
  · have t : b ^ 3 = a * a * a ^ 2 := cube h k
    rw [t, ← sq, ← pow_add]
    exact e
  · have t : a ^ 4 * r.s1 = r.s1 * a ^ 4 := by
      change a ^ 4 = d * d at e
      rw [e]
      exact squareMove p s
    exact (commPair h k t).2 r.comm13

def to4 (r : B4CentralRep G) : Orb4Rep G where
  a := r.s1 * r.s2 * r.s3
  b := r.s1 * r.s2 * r.s3 * r.s1
  ha4 := (delta r.toB4Rep).2.2.2.trans r.twist_one
  hb3 := (facts4 r.toB4Rep).2.2.2.2.2.2.2.1.trans r.twist_one
  hcomm := (facts4 r.toB4Rep).2.2.2.2.2.2.2.2

def first (o : Orb4Rep G) := o.a⁻¹ * o.b
def second (o : Orb4Rep G) := o.a * first o * o.a⁻¹
def third (o : Orb4Rep G) := o.a * second o * o.a⁻¹

lemma recover4 (o : Orb4Rep G) :
    let x := first o
    let y := second o
    let z := third o
    x * y * z = o.a ∧ x * z = z * x ∧
    x * y * x = y * x * y ∧ y * z * y = z * y * z := by
  intro x y z
  have h : o.a * x = y * o.a := (inv_mul_cancel_right _ _).symm
  have k : o.a * y = z * o.a := (inv_mul_cancel_right _ _).symm
  have b : o.a * x = o.b := mul_inv_cancel_left _ _
  have ha : o.a ^ 4 = 1 := o.ha4
  have hb : o.b ^ 3 = 1 := o.hb3
  have e : x * y * z = o.a := by
    apply mul_left_cancel (a := o.a)
    apply mul_right_cancel (b := o.a ^ 2)
    rw [← cube h k, b, hb, ← sq, ← pow_add]
    exact ha.symm
  have c : x * z = z * x := by
    have t : o.a ^ 4 * x = x * o.a ^ 4 := by rw [ha, one_mul, mul_one]
    apply (commPair h k t).1
    rw [b]
    exact o.hcomm
  refine ⟨e, c, ?_, ?_⟩
  · apply mul_right_cancel (b := z)
    calc
      _ = (x * y * z) * x := by rw [mul_assoc (x * y), c, ← mul_assoc]
      _ = y * (x * y * z) := by rw [e, h]
      _ = _ := by simp only [mul_assoc]
  · apply mul_left_cancel (a := x)
    calc
      _ = (x * y * z) * y := by simp only [mul_assoc]
      _ = z * (x * y * z) := by rw [e, k]
      _ = _ := by rw [mul_assoc x y z, ← mul_assoc z x, ← c, mul_assoc, mul_assoc z]

def lift4 (o : Orb4Rep G) : B4Rep G where
  s1 := first o
  s2 := second o
  s3 := third o
  braid12 := (recover4 o).2.2.1
  braid23 := (recover4 o).2.2.2
  comm13 := (recover4 o).2.1

def of4 (o : Orb4Rep G) : B4CentralRep G where
  toB4Rep := lift4 o
  twist_one := by
    have e : (first o * second o * third o) ^ 4 = b4FullTwist (lift4 o) :=
      (delta (lift4 o)).2.2.2
    rw [(recover4 o).1] at e
    exact e.symm.trans o.ha4

lemma back4 (r : B4CentralRep G) : of4 (to4 r) = r := by
  let a := r.s1 * r.s2 * r.s3
  have h : a * r.s1 = r.s2 * a := (shifts r.toB4Rep).1
  have k : a * r.s2 = r.s3 * a := (shifts r.toB4Rep).2
  have e : first (to4 r) = r.s1 := inv_mul_cancel_left a r.s1
  have f : second (to4 r) = r.s2 := by
    change a * first (to4 r) * a⁻¹ = _
    rw [e, h, mul_inv_cancel_right]
  have g : third (to4 r) = r.s3 := by
    change a * second (to4 r) * a⁻¹ = _
    rw [f, k, mul_inv_cancel_right]
  exact eqRep (of4 (to4 r)) r e f g
  where
    eqRep (u v : B4CentralRep G) (h : u.s1 = v.s1) (k : u.s2 = v.s2)
        (l : u.s3 = v.s3) : u = v := by
      rcases u with ⟨⟨_, _, _, _, _, _⟩, _⟩
      rcases v with ⟨⟨_, _, _, _, _, _⟩, _⟩
      congr 2

lemma forth4 (o : Orb4Rep G) : to4 (of4 o) = o := by
  have e : (to4 (of4 o)).a = o.a := (recover4 o).1
  have f : (to4 (of4 o)).b = o.b := by
    change (to4 (of4 o)).a * first o = _
    rw [e]
    exact mul_inv_cancel_left _ _
  exact eqOrb _ _ e f
  where
    eqOrb (u v : Orb4Rep G) (h : u.a = v.a) (k : u.b = v.b) : u = v := by
      cases u
      cases v
      congr 1

lemma classify (n p : Nat) (hn : 3 ≤ n) (hp : 2 ≤ p) :
    (n * p < 2 * (n + p) ↔ (n - 2) * (p - 2) < 4) ∧
    (n = 3 → (n * p < 2 * (n + p) ↔ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5)) ∧
    (n = 4 → (n * p < 2 * (n + p) ↔ p = 2 ∨ p = 3)) ∧
    (n = 5 → (n * p < 2 * (n + p) ↔ p = 2 ∨ p = 3)) ∧
    (6 ≤ n → (n * p < 2 * (n + p) ↔ p = 2)) := by
  have e : n * p < 2 * (n + p) ↔ (n - 2) * (p - 2) < 4 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    constructor <;> intro h <;> nlinarith
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    omega
  · rintro rfl
    omega
  · rintro rfl
    omega
  · intro hn6
    rw [e]
    constructor
    · intro h
      by_contra hp2
      have := Nat.mul_le_mul (show 4 ≤ n - 2 by omega) (show 1 ≤ p - 2 by omega)
      omega
    · rintro rfl
      simp

def swap4 (i j : Fin 4) : Perm4 :=
  let s := Equiv.swap i j
  ⟨s, s.symm, s.left_inv, s.right_inv⟩

lemma permEq {p q : Perm4}
    (h : ∀ i, Perm4.toFun p i = Perm4.toFun q i) : p = q := by
  have k : ∀ i, Perm4.invFun p i = Perm4.invFun q i := by
    intro i
    rw [← Perm4.left_inv p (Perm4.invFun q i), h, Perm4.right_inv]
  cases p
  cases q
  have := funext h
  have := funext k
  congr 1

def swaps : B4CentralRep sym4Group where
  s1 := swap4 0 1
  s2 := swap4 1 2
  s3 := swap4 2 3
  braid12 := by apply permEq; decide
  braid23 := by apply permEq; decide
  comm13 := by apply permEq; decide
  twist_one := by apply permEq; decide

lemma witness :
    gPow sym4Group swaps.s1 2 = sym4Group.one ∧
    swaps.s1 ≠ sym4Group.one ∧
    gPow sym4Group (sym4Group.mul (sym4Group.mul swaps.s1 swaps.s2) swaps.s3) 2 ≠
      sym4Group.one := by
  refine ⟨?_, ?_, ?_⟩
  · apply permEq
    decide
  · intro h
    have e : (1 : Fin 4) = 0 := congrArg (fun p : Perm4 => p.toFun 0) h
    exact one_ne_zero e
  · intro h
    have e : (2 : Fin 4) = 0 := congrArg (fun p : Perm4 => p.toFun 0) h
    exact (by decide : (2 : Fin 4) ≠ 0) e

end BraidProof

open BraidProof

theorem OMA.solution : type_of% @OMA.S_mo_404499.main := by
  refine ⟨classify, ?_, ?_, swaps, witness⟩
  · intro G
    exact ⟨facts3, to3, of3, back3, forth3⟩
  · intro G
    exact ⟨facts4, to4, of4, back4, forth4⟩
