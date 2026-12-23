import OMAStatements.S_mo_479717
import Mathlib

-- Problem: mo-479717
-- Upstream: https://mathoverflow.net/questions/479717
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_479717
open S_mo_479717
abbrev CR := S_mo_479717.CommRing
instance (R : CR) : _root_.CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc R.mul_comm R.one_mul R.left_distrib

variable {R : CR} {n : ℕ} {J : SqZeroIdeal R}
abbrev M (R : CR) (n : ℕ) := Matrix (Fin n) (Fin n) R.Carrier
def F (A : Mat R n) : M R n := Matrix.of A
lemma inj {A B : Mat R n} (h : F A = F B) : A = B := h
lemma fa (A B : Mat R n) : F (matAdd A B) = F A + F B := rfl
lemma fi : F (matId R n) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  rfl
lemma sums (f : Fin n → R.Carrier) : sumFin R n f = ∑ i, f i := by
  induction n with
  | zero => rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | succ k ih => rw [Fin.sum_univ_succ, sumFin, ih]; rfl
lemma fm (A B : Mat R n) : F (matMul A B) = F A * F B := by
  ext i j
  exact sums (R := R) (fun k => R.mul (A i k) (B k j))
lemma gi (A : GLMat R n) : F A.mat * F A.inv = 1 := by rw [← fm, A.mul_inv, fi]
lemma ig (A : GLMat R n) : F A.inv * F A.mat = 1 := by rw [← fm, A.inv_mul, fi]

def small (J : SqZeroIdeal R) (X : M R n) := ∀ i j, J.mem (X i j)
lemma sm (m : LieMat J n) : small J (F m.mat) := m.entries_mem
lemma memsum (f : Fin n → R.Carrier) (h : ∀ i, J.mem (f i)) : J.mem (∑ i, f i) := by
  induction n with
  | zero => rw [Finset.univ_eq_empty, Finset.sum_empty]; exact J.zero_mem
  | succ k ih => rw [Fin.sum_univ_succ]; exact J.add_mem (h _) (ih _ (fun i => h i.succ))
variable {X Y : M R n}
lemma left (h : small J Y) (A : M R n) : small J (A * Y) := by
  intro i j
  rw [Matrix.mul_apply]
  exact memsum _ (fun k => J.mul_mem_left _ (h k j))
lemma right (h : small J X) (A : M R n) : small J (X * A) := by
  intro i j
  rw [Matrix.mul_apply]
  apply memsum
  intro k
  rw [mul_comm]
  exact J.mul_mem_left _ (h i k)
lemma vanish (h : small J X) (g : small J Y) : X * Y = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero (fun k _ => J.sq_zero (h i k) (g k j))
lemma congAct (m : LieMat J n) (A : Mat R n) : MatCong J (lieActMat m A) A := by
  have h : small J (F (lieActMat m A) - F A) := by
    rw [lieActMat, fa, fm, add_sub_cancel_left]
    exact right (sm m) _
  exact h
lemma adsmall (A : GLMat R n) (m : LieMat J n) : small J (F (adMat A m)) := by
  rw [adMat, fm, fm]
  exact right (left (sm m) _) _
lemma intertwine (A : GLMat R n) (m : LieMat J n) :
    F (adMat A m) * F A.mat = F A.mat * F m.mat := by
  rw [adMat, fm, fm, mul_assoc, ig, mul_one]
lemma cancelA (A : GLMat R n) (h : X * F A.mat = Y * F A.mat) : X = Y := by
  simpa only [mul_assoc, gi, mul_one] using congrArg (· * F A.inv) h

lemma powers (x : R.Carrier) (k : ℕ) : rpow R x k = x ^ k := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [rpow, ih, pow_succ']; rfl
lemma counts (R : CR) (k : ℕ) : rnsmul R k R.one = (k : R.Carrier) := by
  induction k with
  | zero => rw [Nat.cast_zero]; rfl
  | succ k ih => rw [rnsmul, ih, Nat.cast_succ, add_comm]; rfl
lemma expansion {S : Type} [CommRing S] (x c : S) (hc : c * c = 0) (k : ℕ) :
    (x+c)^(k+1) = x^(k+1) + ((k+1 : ℕ) : S) * x^k * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (x+c), ih, add_mul, mul_add (_ * c),
      mul_assoc _ c c, hc, mul_zero]
    push_cast
    ring

def pack (S : Type) [CommRing S] : CR :=
  ⟨S, 0, 1, (· + ·), Neg.neg, (· * ·), add_assoc, zero_add, add_neg_cancel,
    add_comm, mul_assoc, one_mul, mul_comm, mul_add⟩

open TrivSqZeroExt
lemma dsq {S : Type} [CommRing S] (a b : DualNumber S) (ha : a.fst = 0) (hb : b.fst = 0) : a * b = 0 := by
  apply TrivSqZeroExt.ext <;> simp [ha, hb]

def back (A : M R n) : Mat R n := fun i j => A i j

def idealD (S : Type) [CommRing S] : SqZeroIdeal (pack (DualNumber S)) where
  mem x := (show DualNumber S from x).fst = 0
  zero_mem := rfl
  add_mem := by
    intro a b ha hb
    change (a : DualNumber S).fst + (b : DualNumber S).fst = 0
    rw [ha, hb, add_zero]
  neg_mem := by
    intro a ha
    change -(a : DualNumber S).fst = 0
    rw [ha, neg_zero]
  mul_mem_left := by
    intro r a ha
    change (r : DualNumber S).fst * (a : DualNumber S).fst = 0
    rw [ha, mul_zero]
  sq_zero := by
    intro a b ha hb
    change (a : DualNumber S) * (b : DualNumber S) = 0
    exact dsq (S := S) a b ha hb

def swapG : GLMat (pack (DualNumber ℤ)) 2 where
  mat := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  mul_inv := by funext i j; fin_cases i <;> fin_cases j <;> rfl
  inv_mul := by funext i j; fin_cases i <;> fin_cases j <;> rfl

def diagL : LieMat (idealD ℤ) 2 where
  mat := !![inr (1 : ℤ), 0; 0, 0]
  entries_mem := by intro i j; fin_cases i <;> fin_cases j <;> rfl

end OMA.Aux_mo_479717

open OMA.S_mo_479717 OMA.Aux_mo_479717 TrivSqZeroExt

theorem OMA.solution : type_of% @OMA.S_mo_479717.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R J n
    refine ⟨?_, ?_, congAct, ?_, adsmall, ?_, ?_, ?_⟩
    · intro A
      apply inj
      have z : F (lieZero J n).mat = 0 := rfl
      rw [lieActMat, fa, fm, z, zero_mul, add_zero]
    · intro m l A
      apply inj
      simp only [lieActMat, lieAdd, fa, fm]
      rw [mul_add, ← mul_assoc, vanish (sm m) (sm l), zero_mul, add_zero, add_mul]
      abel
    · intro m A
      let D := F A.inv * (1 - F m.mat)
      refine ⟨back D, ?_, ?_⟩
      · apply inj
        rw [fm, fi, lieActMat, fa, fm]
        change (F A.mat + F m.mat * F A.mat) * (F A.inv * (1 - F m.mat)) = 1
        rw [← mul_assoc, add_mul, mul_assoc, gi, mul_one, add_mul, one_mul, mul_sub,
          mul_one, vanish (sm m) (sm m)]
        abel
      · apply inj
        rw [fm, fi, lieActMat, fa, fm]
        change F A.inv * (1 - F m.mat) * (F A.mat + F m.mat * F A.mat) = 1
        rw [mul_assoc, sub_mul, one_mul, mul_add (F m.mat), ← mul_assoc,
          vanish (sm m) (sm m), zero_mul, add_zero, add_sub_cancel_right, ig]
    · intro A B m h
      apply inj
      apply cancelA B
      have d : small J (F A.mat - F B.mat) := h
      have h₁ := vanish (adsmall A m) d
      have h₂ := vanish d (sm m)
      rw [mul_sub, sub_eq_zero, intertwine] at h₁
      rw [sub_mul, sub_eq_zero] at h₂
      rw [← h₁, h₂, intertwine]
    · intro A B m C h
      apply inj
      apply cancelA C
      rw [intertwine, h, fm, fm, fm, ← mul_assoc, mul_assoc _ (F A.inv), ig,
        mul_one, mul_assoc, mul_assoc, intertwine]
    · intro E he A B m l
      dsimp only
      rw [he _ _ _ _ (congAct m A.mat) (congAct l B.mat)]
      apply inj
      simp only [lieActMat, fa, fm]
      rw [add_mul, mul_add, mul_add, vanish (right (sm m) _) (right (sm l) _),
        add_mul, mul_add (F m.mat), mul_add (F (adMat A l)),
        vanish (sm m) (sm _), vanish (adsmall A l) (sm _),
        ← mul_assoc (F (adMat A l)), intertwine, mul_assoc, mul_assoc]
      abel
  · intro R J p hp hc
    refine ⟨?_, ?_, ?_⟩
    · intro m x hx
      cases p with
      | zero => omega
      | succ k =>
        rw [counts] at hc
        unfold IsAlphaP at *
        rw [powers] at hx ⊢
        change x ^ (k+1) = 0 at hx
        change ((k+1 : ℕ) : R.Carrier) = 0 at hc
        change (x + m.valT) ^ (k+1) = 0
        rw [expansion _ _ (J.sq_zero m.valT_mem m.valT_mem), hx, hc, zero_mul, zero_mul, add_zero]
    · intro m l x
      change x + l.valT + m.valT = x + (m.valT + l.valT)
      abel
    · intro m l x y
      change x + m.valT + (y + l.valT) = x + y + (m.valT + l.valT)
      abel
  · let S := DualNumber (ZMod 2)
    let e : S := inr (1 : ZMod 2)
    let x : DualNumber S := inl e
    let c : DualNumber S := inr (1 : S)
    refine ⟨_, idealD S, x, (0 : DualNumber S), ⟨0, rfl⟩, ⟨c, rfl⟩, ?_, ?_, ?_, ?_⟩
    · change (1 : DualNumber (DualNumber (ZMod 2))) + (1 + 0) = 0
      rw [add_zero, ← inl_one, ← inl_add, ← inl_one, ← inl_add]
      have hz : (1 : ZMod 2) + 1 = 0 := by decide
      rw [hz, inl_zero, inl_zero]
    · change x * (x * 1) = 0
      rw [mul_one]
      unfold x e
      rw [← inl_mul, inr_mul_inr, inl_zero]
    · change (0 : DualNumber S) * (0 * 1) = 0
      rw [zero_mul]
    intro h
    have hh := congrArg (fun a : DualNumber S => a.snd.snd) h
    exact (zero_ne_one : (0 : ZMod 2) ≠ 1) hh
  · refine ⟨_, idealD ℤ, swapG, swapG, lieZero _ _, diagL, ?_⟩
    intro h
    have hh := congrArg (fun a : Mat (pack (DualNumber ℤ)) 2 =>
      (show DualNumber ℤ from a 0 0).snd) h
    exact (zero_ne_one : (0 : ℤ) ≠ 1) hh
