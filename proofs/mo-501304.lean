import OMAStatements.S_mo_501304
import Mathlib

open OMA.S_mo_501304

namespace OMA.P_mo_501304

open Finset

instance instACG (A : AbGroup) : AddCommGroup A.Carrier where
  add := A.add
  add_assoc := A.add_assoc
  zero := A.zero
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg := A.neg
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := @nsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩)

theorem hadd {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y
theorem hzero {A B : AbGroup} (f : AbHom A B) : f.toFun 0 = 0 := f.map_zero
theorem hneg {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) : f.toFun (-x) = -f.toFun x :=
  f.map_neg x
theorem hsub {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := by
  rw [sub_eq_add_neg, hadd, hneg, ← sub_eq_add_neg]

def toAH {A B : AbGroup} (f : AbHom A B) : A.Carrier →+ B.Carrier where
  toFun := f.toFun
  map_zero' := f.map_zero
  map_add' := f.map_add

theorem hsum {A B : AbGroup} (f : AbHom A B) (s : Finset ℕ) (g : ℕ → A.Carrier) :
    f.toFun (∑ i ∈ s, g i) = ∑ i ∈ s, f.toFun (g i) := map_sum (toAH f) g s

theorem abext {A B : AbGroup} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk f1 _ _ _ =>
    cases g with
    | mk g1 _ _ _ =>
      have : f1 = g1 := funext h
      subst this
      rfl

theorem ext1 {A B : GradedAb} {f g : Hom1 A B} (h : ∀ p x, (f p).toFun x = (g p).toFun x) :
    f = g := funext fun p => abext (h p)
theorem ext2 {A B : GradedAb} {f g : Hom2 A B} (h : ∀ p x, (f p).toFun x = (g p).toFun x) :
    f = g := funext fun p => abext (h p)
theorem ext3 {A B : GradedAb} {f g : Hom3 A B} (h : ∀ p x, (f p).toFun x = (g p).toFun x) :
    f = g := funext fun p => abext (h p)

theorem pw1 {A B : GradedAb} {f g : Hom1 A B} (h : f = g) (p : Int) (x : (A.deg p).Carrier) :
    (f p).toFun x = (g p).toFun x := by rw [h]
theorem pw2 {A B : GradedAb} {f g : Hom2 A B} (h : f = g) (p : Int) (x : (A.deg p).Carrier) :
    (f p).toFun x = (g p).toFun x := by rw [h]

def h0zero (A B : GradedAb) : Hom0 A B := fun p => abZero (A.deg p) (B.deg p)
def h0neg {A B : GradedAb} (h : Hom0 A B) : Hom0 A B := fun p => abNeg (h p)
def h0add {A B : GradedAb} (h k : Hom0 A B) : Hom0 A B := fun p => abAdd (h p) (k p)

theorem h0z (A B : GradedAb) (p : Int) (x : (A.deg p).Carrier) : (h0zero A B p).toFun x = 0 := rfl
theorem h0n {A B : GradedAb} (h : Hom0 A B) (p : Int) (x : (A.deg p).Carrier) :
    (h0neg h p).toFun x = -(h p).toFun x := rfl
theorem h0a {A B : GradedAb} (h k : Hom0 A B) (p : Int) (x : (A.deg p).Carrier) :
    (h0add h k p).toFun x = (h p).toFun x + (k p).toFun x := rfl

theorem z1 (A B : GradedAb) (p : Int) (x : (A.deg p).Carrier) : (zeroHom1 A B p).toFun x = 0 := rfl
theorem a1 {A B : GradedAb} (f g : Hom1 A B) (p : Int) (x : (A.deg p).Carrier) :
    (addHom1 f g p).toFun x = (f p).toFun x + (g p).toFun x := rfl
theorem n1 {A B : GradedAb} (f : Hom1 A B) (p : Int) (x : (A.deg p).Carrier) :
    (negHom1 f p).toFun x = -(f p).toFun x := rfl
theorem s1 {A B : GradedAb} (f g : Hom1 A B) (p : Int) (x : (A.deg p).Carrier) :
    (subHom1 f g p).toFun x = (f p).toFun x - (g p).toFun x := (sub_eq_add_neg _ _).symm
theorem z2 (A B : GradedAb) (p : Int) (x : (A.deg p).Carrier) : (zeroHom2 A B p).toFun x = 0 := rfl
theorem a2 {A B : GradedAb} (f g : Hom2 A B) (p : Int) (x : (A.deg p).Carrier) :
    (addHom2 f g p).toFun x = (f p).toFun x + (g p).toFun x := rfl
theorem n2 {A B : GradedAb} (f : Hom2 A B) (p : Int) (x : (A.deg p).Carrier) :
    (negHom2 f p).toFun x = -(f p).toFun x := rfl
theorem s2 {A B : GradedAb} (f g : Hom2 A B) (p : Int) (x : (A.deg p).Carrier) :
    (subHom2 f g p).toFun x = (f p).toFun x - (g p).toFun x := (sub_eq_add_neg _ _).symm
theorem z3 (A B : GradedAb) (p : Int) (x : (A.deg p).Carrier) : (zeroHom3 A B p).toFun x = 0 := rfl
theorem s3 {A B : GradedAb} (f g : Hom3 A B) (p : Int) (x : (A.deg p).Carrier) :
    (subHom3 f g p).toFun x = (f p).toFun x - (g p).toFun x := (sub_eq_add_neg _ _).symm

theorem c10 {A B C : GradedAb} (f : Hom1 B C) (g : Hom0 A B) (p : Int) (x : (A.deg p).Carrier) :
    (comp10 f g p).toFun x = (f p).toFun ((g p).toFun x) := rfl
theorem c01 {A B C : GradedAb} (f : Hom0 B C) (g : Hom1 A B) (p : Int) (x : (A.deg p).Carrier) :
    (comp01 f g p).toFun x = (f (p + 1)).toFun ((g p).toFun x) := rfl
theorem c11 {A B C : GradedAb} (f : Hom1 B C) (g : Hom1 A B) (p : Int) (x : (A.deg p).Carrier) :
    (comp11 f g p).toFun x = (f (p + 1)).toFun ((g p).toFun x) := rfl
theorem c12 {A B C : GradedAb} (f : Hom1 B C) (g : Hom2 A B) (p : Int) (x : (A.deg p).Carrier) :
    (comp12 f g p).toFun x = (f (p + 1 + 1)).toFun ((g p).toFun x) := rfl
theorem c21 {A B C : GradedAb} (f : Hom2 B C) (g : Hom1 A B) (p : Int) (x : (A.deg p).Carrier) :
    (comp21 f g p).toFun x = (f (p + 1)).toFun ((g p).toFun x) := rfl

theorem sum2 {A B : GradedAb} (f : Nat → Hom2 A B) (n : Nat) (p : Int) (x : (A.deg p).Carrier) :
    (sumHom2 f n p).toFun x = ∑ i ∈ range n, (f i p).toFun x := by
  induction n with
  | zero => rw [sum_range_zero]; rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

theorem sum3 {A B : GradedAb} (f : Nat → Hom3 A B) (n : Nat) (p : Int) (x : (A.deg p).Carrier) :
    (sumHom3 f n p).toFun x = ∑ i ∈ range n, (f i p).toFun x := by
  induction n with
  | zero => rw [sum_range_zero]; rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

theorem dsq (C : CochainComplex) (p : Int) (y : (C.gr.deg p).Carrier) :
    (C.d (p + 1)).toFun ((C.d p).toFun y) = 0 := pw2 C.d_sq p y

theorem cyc1 {Q E : CochainComplex} {a : Hom1 Q.gr E.gr} (h : IsCocycle1 Q E a) (p : Int)
    (x : (Q.gr.deg p).Carrier) :
    (E.d (p + 1)).toFun ((a p).toFun x) + (a (p + 1)).toFun ((Q.d p).toFun x) = 0 := pw2 h p x

theorem mcap {C : CochainComplex} (D : FormalDef C) (n : Nat) (p : Int) (x : (C.gr.deg p).Carrier) :
    ∑ i ∈ range (n + 1), (D.d i (p + 1)).toFun ((D.d (n - i) p).toFun x) = 0 := by
  have e := pw2 (D.mc n) p x
  simp only [sum2, c11, z2] at e
  exact e

theorem resap {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q)
    (a : Nat → Hom1 Q.gr E.gr) (m : Nat) (p : Int) (x : (Q.gr.deg p).Carrier) :
    (liftResidual DE DQ a m p).toFun x = ∑ i ∈ range (m + 1),
      ((DE.d i (p + 1)).toFun ((a (m - i) p).toFun x) +
        (a (m - i) (p + 1)).toFun ((DQ.d i p).toFun x)) := by
  simp only [liftResidual, sum2, a2, c11]

/-! combinatorics -/

theorem refl_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → M) :
    ∑ i ∈ range (n + 1), F i (n - i) = ∑ i ∈ range (n + 1), F (n - i) i := by
  rw [← sum_range_reflect (fun i => F (n - i) i) (n + 1)]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  show F i (n - i) = F (n - (n + 1 - 1 - i)) (n + 1 - 1 - i)
  congr 1 <;> omega

theorem tri_swap {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → ℕ → M) (k : ℕ) :
    ∑ i ∈ range (k + 1), ∑ j ∈ range (k - i + 1), F i j (k - i - j) =
      ∑ i ∈ range (k + 1), ∑ j ∈ range (k - i + 1), F j i (k - i - j) := by
  have h := Finset.sum_comm' (s := range (k + 1)) (t := fun i => range (k - i + 1))
    (s' := fun j => range (k - j + 1)) (t' := range (k + 1))
    (f := fun i j => F i j (k - i - j)) (by intro i j; simp only [mem_range]; omega)
  refine h.trans ?_
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  show F b a (k - b - a) = F b a (k - a - b)
  rw [Nat.sub_right_comm]

theorem tri_regroup {M : Type*} [AddCommMonoid M] (H : ℕ → ℕ → ℕ → M) (k : ℕ) :
    ∑ i ∈ range (k + 1), ∑ j ∈ range (k - i + 1), H i j (k - i - j) =
      ∑ l ∈ range (k + 1), ∑ i ∈ range (k - l + 1), H i (k - l - i) l := by
  have e1 : ∀ i ∈ range (k + 1), ∑ j ∈ range (k - i + 1), H i j (k - i - j) =
      ∑ j ∈ range (k - i + 1), H i (k - i - j) j :=
    fun i _ => refl_sum (k - i) (fun j l => H i j l)
  rw [sum_congr rfl e1]
  have h := Finset.sum_comm' (s := range (k + 1)) (t := fun i => range (k - i + 1))
    (s' := fun j => range (k - j + 1)) (t' := range (k + 1))
    (f := fun i j => H i (k - i - j) j) (by intro i j; simp only [mem_range]; omega)
  refine h.trans ?_
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  show H b (k - b - a) a = H b (k - a - b) a
  rw [Nat.sub_right_comm]

/-! core convolution identity -/

theorem conv {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q)
    (b : Nat → Hom1 Q.gr E.gr) (k : Nat) (p : Int) (x : (Q.gr.deg p).Carrier) :
    ∑ i ∈ range (k + 1), ((DE.d i (p + 1 + 1)).toFun ((liftResidual DE DQ b (k - i) p).toFun x) -
      (liftResidual DE DQ b (k - i) (p + 1)).toFun ((DQ.d i p).toFun x)) = 0 := by
  have hT1 : ∑ i ∈ range (k + 1), ∑ j ∈ range (k - i + 1),
      (DE.d i (p + 1 + 1)).toFun ((DE.d j (p + 1)).toFun ((b (k - i - j) p).toFun x)) = 0 :=
    (tri_regroup (fun i j l => (DE.d i (p + 1 + 1)).toFun ((DE.d j (p + 1)).toFun ((b l p).toFun x))) k).trans
      (sum_eq_zero fun l _ => mcap DE (k - l) (p + 1) _)
  have hT4 : ∑ i ∈ range (k + 1), ∑ j ∈ range (k - i + 1),
      (b (k - i - j) (p + 1 + 1)).toFun ((DQ.d j (p + 1)).toFun ((DQ.d i p).toFun x)) = 0 := by
    refine (tri_regroup (fun i j l => (b l (p + 1 + 1)).toFun
      ((DQ.d j (p + 1)).toFun ((DQ.d i p).toFun x))) k).trans ?_
    refine sum_eq_zero fun l _ => ?_
    show ∑ i ∈ range (k - l + 1), (b l (p + 1 + 1)).toFun
      ((DQ.d (k - l - i) (p + 1)).toFun ((DQ.d i p).toFun x)) = 0
    have hm2 : ∑ i ∈ range (k - l + 1), (DQ.d (k - l - i) (p + 1)).toFun ((DQ.d i p).toFun x) = 0 :=
      (refl_sum (k - l) (fun i j => (DQ.d i (p + 1)).toFun ((DQ.d j p).toFun x))).symm.trans
        (mcap DQ (k - l) p x)
    rw [← hsum, hm2, hzero]
  have hT23 : ∑ i ∈ range (k + 1), ∑ j ∈ range (k - i + 1),
      (DE.d i (p + 1 + 1)).toFun ((b (k - i - j) (p + 1)).toFun ((DQ.d j p).toFun x)) =
      ∑ i ∈ range (k + 1), ∑ j ∈ range (k - i + 1),
      (DE.d j (p + 1 + 1)).toFun ((b (k - i - j) (p + 1)).toFun ((DQ.d i p).toFun x)) :=
    tri_swap (fun i j l => (DE.d i (p + 1 + 1)).toFun ((b l (p + 1)).toFun ((DQ.d j p).toFun x))) k
  simp only [resap, hsum, hadd, sum_sub_distrib, sum_add_distrib]
  linear_combination (norm := abel) hT1 + hT23 - hT4

/-! residual lemmas -/

theorem res0 {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q)
    (a : Nat → Hom1 Q.gr E.gr) : liftResidual DE DQ a 0 = diff1 Q E (a 0) := by
  apply ext2; intro p x
  rw [resap]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, DE.d_zero, DQ.d_zero, diff1,
    a2, c11]

theorem res_succ {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q)
    (b : Nat → Hom1 Q.gr E.gr) (n : Nat) (p : Int) (x : (Q.gr.deg p).Carrier) :
    (liftResidual DE DQ b (n + 1) p).toFun x = (obNext DE DQ b n p).toFun x +
      ((E.d (p + 1)).toFun ((b (n + 1) p).toFun x) + (b (n + 1) (p + 1)).toFun ((Q.d p).toFun x)) := by
  rw [resap, sum_range_succ']
  simp only [obNext, sum2, a2, c11, Nat.add_sub_add_right, Nat.sub_zero, DE.d_zero, DQ.d_zero]

theorem res_congr {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q)
    (a b : Nat → Hom1 Q.gr E.gr) (m : Nat) (h : ∀ j, j ≤ m → a j = b j) :
    liftResidual DE DQ a m = liftResidual DE DQ b m := by
  unfold liftResidual
  congr 1
  funext i
  rw [h (m - i) (Nat.sub_le _ _)]

theorem obNext_congr {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q)
    (a b : Nat → Hom1 Q.gr E.gr) (n : Nat) (h : ∀ j, j ≤ n → a j = b j) :
    obNext DE DQ a n = obNext DE DQ b n := by
  unfold obNext
  congr 1
  funext i
  rw [h (n - i) (Nat.sub_le _ _)]

theorem upd_eq {A B : GradedAb} (a : Nat → Hom1 A B) (k : Nat) (v : Hom1 A B) :
    updateAt a k v k = v := if_pos rfl
theorem upd_ne {A B : GradedAb} (a : Nat → Hom1 A B) (k : Nat) (v : Hom1 A B) (m : Nat)
    (h : m ≠ k) : updateAt a k v m = a m := if_neg h

theorem obNext_cyc {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q)
    (a : Nat → Hom1 Q.gr E.gr) (n : Nat) (hl : ExtLiftUpTo DE DQ n a) :
    IsCocycle2 Q E (obNext DE DQ a n) := by
  have hl' : ∀ m, m ≤ n → liftResidual DE DQ a m = zeroHom2 Q.gr E.gr := hl
  apply ext3; intro p x
  have h := conv DE DQ a (n + 1) p x
  rw [sum_range_succ'] at h
  simp only [Nat.add_sub_add_right, Nat.sub_zero, DE.d_zero, DQ.d_zero, hl' _ (Nat.sub_le _ _), z2,
    hzero, sub_self, sum_const_zero, zero_add] at h
  have S1 := congrArg (E.d (p + 1 + 1)).toFun (res_succ DE DQ a n p x)
  have S2 := res_succ DE DQ a n (p + 1) ((Q.d p).toFun x)
  simp only [hadd, dsq, hzero, zero_add, add_zero] at S1 S2
  simp only [diff2, s3, z3, c12, c21]
  linear_combination (norm := abel) h - S1 + S2

theorem ext_step {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q)
    (a : Nat → Hom1 Q.gr E.gr) (n : Nat) (hl : ExtLiftUpTo DE DQ n a) (b : Hom1 Q.gr E.gr)
    (hb : diff1 Q E b = obNext DE DQ a n) :
    ExtLiftUpTo DE DQ (n + 1) (updateAt a (n + 1) (negHom1 b)) := by
  intro m hm
  rcases Nat.lt_or_ge m (n + 1) with h | h
  · rw [res_congr DE DQ (updateAt a (n + 1) (negHom1 b)) a m
      (fun j hj => upd_ne a (n + 1) _ j (by omega))]
    exact hl m (by omega)
  · obtain rfl : m = n + 1 := by omega
    apply ext2; intro p x
    rw [res_succ, obNext_congr DE DQ (updateAt a (n + 1) (negHom1 b)) a n
      (fun j hj => upd_ne a (n + 1) _ j (by omega)), upd_eq]
    have e := pw2 hb p x
    simp only [diff1, a2, c11] at e
    simp only [n1, hneg, z2]
    linear_combination (norm := abel) -e

theorem obNext_thm {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q)
    (a : Nat → Hom1 Q.gr E.gr) (n : Nat) (hl : ExtLiftUpTo DE DQ n a) :
    IsCocycle2 Q E (obNext DE DQ a n) ∧
      ((∃ an1 : Hom1 Q.gr E.gr, ExtLiftUpTo DE DQ (n + 1) (updateAt a (n + 1) an1)) ↔
        IsCoboundary2 Q E (obNext DE DQ a n)) := by
  refine ⟨obNext_cyc DE DQ a n hl, ⟨?_, ?_⟩⟩
  · rintro ⟨an1, hl1⟩
    refine ⟨negHom1 an1, ?_⟩
    apply ext2; intro p x
    have e := pw2 (hl1 (n + 1) le_rfl) p x
    rw [res_succ, obNext_congr DE DQ (updateAt a (n + 1) an1) a n
      (fun j hj => upd_ne a (n + 1) an1 j (by omega)), upd_eq] at e
    simp only [diff1, a2, c11, n1, hneg, z2] at e ⊢
    linear_combination (norm := abel) -e
  · rintro ⟨b, hb⟩
    exact ⟨negHom1 b, ext_step DE DQ a n hl b hb⟩

theorem base_lift {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q)
    (a0 : Hom1 Q.gr E.gr) (ha0 : IsCocycle1 Q E a0) : ExtLiftUpTo DE DQ 0 (fun _ => a0) := by
  intro m hm
  obtain rfl : m = 0 := by omega
  rw [res0]
  exact ha0

theorem res1 {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q)
    (a : Nat → Hom1 Q.gr E.gr) (h : liftResidual DE DQ a 1 = zeroHom2 Q.gr E.gr) :
    IsCoboundary2 Q E (ob1 DE DQ (a 0)) := by
  refine ⟨negHom1 (a 1), ?_⟩
  apply ext2; intro p x
  have e := pw2 h p x
  rw [resap] at e
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, DE.d_zero,
    DQ.d_zero, z2] at e
  simp only [diff1, ob1, yoneda11, ksClass, a2, c11, n1, hneg]
  linear_combination (norm := abel) -e

def buildLift {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q) (a0 : Hom1 Q.gr E.gr)
    (ha0 : IsCocycle1 Q E a0)
    (s : ∀ w : Hom2 Q.gr E.gr, IsCocycle2 Q E w → { b : Hom1 Q.gr E.gr // diff1 Q E b = w }) :
    (n : Nat) → { a : Nat → Hom1 Q.gr E.gr // a 0 = a0 ∧ ExtLiftUpTo DE DQ n a }
  | 0 => ⟨fun _ => a0, rfl, base_lift DE DQ a0 ha0⟩
  | n + 1 =>
    ⟨updateAt (buildLift DE DQ a0 ha0 s n).1 (n + 1)
        (negHom1 (s (obNext DE DQ (buildLift DE DQ a0 ha0 s n).1 n)
          (obNext_cyc DE DQ _ n (buildLift DE DQ a0 ha0 s n).2.2)).1),
     by rw [upd_ne _ (n + 1) _ 0 (by omega)]; exact (buildLift DE DQ a0 ha0 s n).2.1,
     ext_step DE DQ _ n (buildLift DE DQ a0 ha0 s n).2.2 _
       (s (obNext DE DQ (buildLift DE DQ a0 ha0 s n).1 n)
          (obNext_cyc DE DQ _ n (buildLift DE DQ a0 ha0 s n).2.2)).2⟩

theorem build_agree {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q)
    (a0 : Hom1 Q.gr E.gr) (ha0 : IsCocycle1 Q E a0)
    (s : ∀ w : Hom2 Q.gr E.gr, IsCocycle2 Q E w → { b : Hom1 Q.gr E.gr // diff1 Q E b = w })
    (j k : Nat) : (buildLift DE DQ a0 ha0 s (j + k)).1 j = (buildLift DE DQ a0 ha0 s j).1 j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    show updateAt (buildLift DE DQ a0 ha0 s (j + k)).1 (j + k + 1) _ j = _
    exact upd_ne _ _ _ j (by omega)

/-! cocycle lemmas -/

theorem ks_cyc {C : CochainComplex} (D : FormalDef C) : IsCocycle1 C C (D.d 1) := by
  apply ext2; intro p x
  have e := mcap D 1 p x
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, D.d_zero] at e
  simp only [diff1, a2, c11, z2]
  linear_combination (norm := abel) e

theorem cyc_of_eq {Q E : CochainComplex} {a b : Hom1 Q.gr E.gr} {h : Hom0 Q.gr E.gr}
    (ha : IsCocycle1 Q E a) (hh : subHom1 a b = diff0 Q E h) : IsCocycle1 Q E b := by
  apply ext2; intro p x
  have F1 := congrArg (E.d (p + 1)).toFun (pw1 hh p x)
  have F2 := pw1 hh (p + 1) ((Q.d p).toFun x)
  have F3 := cyc1 ha p x
  simp only [s1, diff0, c10, c01, hsub, dsq, hzero] at F1 F2
  simp only [diff1, a2, c11, z2]
  linear_combination (norm := abel) F3 - F1 - F2

theorem ob1_cyc {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q) (a : Hom1 Q.gr E.gr)
    (ha : IsCocycle1 Q E a) : IsCocycle2 Q E (ob1 DE DQ a) := by
  apply ext3; intro p x
  have K1 := cyc1 (ks_cyc DE) (p + 1) ((a p).toFun x)
  have K2 := congrArg (a (p + 1 + 1)).toFun (cyc1 (ks_cyc DQ) p x)
  have A1 := cyc1 ha (p + 1) ((DQ.d 1 p).toFun x)
  have A2 := congrArg (DE.d 1 (p + 1 + 1)).toFun (cyc1 ha p x)
  simp only [hadd, hzero] at K2 A2
  simp only [diff2, s3, z3, c12, c21, ob1, yoneda11, ksClass, a2, c11, hadd]
  linear_combination (norm := abel) K1 - A2 + A1 - K2

theorem ob1_wd {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q) (a a' : Hom1 Q.gr E.gr)
    (hE : Ext1Eq Q E a a') : Ext2Eq Q E (ob1 DE DQ a) (ob1 DE DQ a') := by
  obtain ⟨h, hh⟩ := hE
  refine ⟨subHom1 (comp01 h (DQ.d 1)) (comp10 (DE.d 1) h), ?_⟩
  apply ext2; intro p x
  have H1 := congrArg (DE.d 1 (p + 1)).toFun (pw1 hh p x)
  have H2 := pw1 hh (p + 1) ((DQ.d 1 p).toFun x)
  have C1 := cyc1 (ks_cyc DE) p ((h p).toFun x)
  have C2 := congrArg (h (p + 1 + 1)).toFun (cyc1 (ks_cyc DQ) p x)
  simp only [s1, diff0, c10, c01, hsub, hadd, hzero] at H1 H2 C2
  simp only [s2, ob1, yoneda11, ksClass, a2, c11, diff1, s1, c10, c01, hsub]
  linear_combination (norm := abel) H1 + H2 + C1 - C2

/-! polynomial lemmas -/

theorem res_shift {E Q : CochainComplex} (DE : PolyDef E) (DQ : PolyDef Q)
    (a : Nat → Hom1 Q.gr E.gr) (k : Nat) :
    liftResidual DE.toFormalDef DQ.toFormalDef a (k + 1) =
      addHom2 (polyDiff1 DE DQ (fun m => a (m + 1)) k) (deltaPoly DE DQ (a 0) k) := by
  apply ext2; intro p x
  rw [resap, sum_range_succ, a2]
  simp only [polyDiff1, resap, deltaPoly, a2, c11, Nat.sub_self]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  rw [show k + 1 - i = k - i + 1 by omega]

theorem pd1_neg {E Q : CochainComplex} (DE : PolyDef E) (DQ : PolyDef Q)
    (b : Nat → Hom1 Q.gr E.gr) (k : Nat) :
    polyDiff1 DE DQ (fun m => negHom1 (b m)) k = negHom2 (polyDiff1 DE DQ b k) := by
  apply ext2; intro p x
  simp only [polyDiff1, resap, n1, n2, hneg, sum_add_distrib, sum_neg_distrib, neg_add]

theorem res_const {E Q : CochainComplex} (DE : PolyDef E) (DQ : PolyDef Q) (a0 : Hom1 Q.gr E.gr)
    (j : Nat) :
    liftResidual DE.toFormalDef DQ.toFormalDef (constPoly1 a0) (j + 1) = deltaPoly DE DQ a0 j := by
  rw [res_shift]
  have hf : (fun m => constPoly1 a0 (m + 1)) = fun _ => zeroHom1 Q.gr E.gr := by
    funext m
    simp only [constPoly1, Nat.add_one_ne_zero, ↓reduceIte]
  rw [hf]
  apply ext2; intro p x
  simp only [a2, polyDiff1, resap, z1, hzero, add_zero, sum_const_zero, zero_add, constPoly1,
    ↓reduceIte]

/-! upper triangular -/

def gfstHom (E Q : GradedAb) (p : Int) : ((gradedDirectSum E Q).deg p).Carrier →+ (E.deg p).Carrier where
  toFun x := x.1
  map_zero' := rfl
  map_add' _ _ := rfl

def gsndHom (E Q : GradedAb) (p : Int) : ((gradedDirectSum E Q).deg p).Carrier →+ (Q.deg p).Carrier where
  toFun x := x.2
  map_zero' := rfl
  map_add' _ _ := rfl

theorem gfst_sum {E Q : GradedAb} (p : Int) (s : Finset ℕ) (f : ℕ → ((gradedDirectSum E Q).deg p).Carrier) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := map_sum (gfstHom E Q p) f s

theorem gsnd_sum {E Q : GradedAb} (p : Int) (s : Finset ℕ) (f : ℕ → ((gradedDirectSum E Q).deg p).Carrier) :
    (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 := map_sum (gsndHom E Q p) f s

theorem ut_fst {E Q : GradedAb} (e : Hom1 E E) (a : Hom1 Q E) (q : Hom1 Q Q) (p : Int)
    (x : ((gradedDirectSum E Q).deg p).Carrier) :
    ((upperTriHom1 e a q p).toFun x).1 = (e p).toFun x.1 + (a p).toFun x.2 := rfl

theorem ut_snd {E Q : GradedAb} (e : Hom1 E E) (a : Hom1 Q E) (q : Hom1 Q Q) (p : Int)
    (x : ((gradedDirectSum E Q).deg p).Carrier) :
    ((upperTriHom1 e a q p).toFun x).2 = (q p).toFun x.2 := rfl

theorem ut_mc {E Q : GradedAb} (e : ℕ → Hom1 E E) (a : ℕ → Hom1 Q E) (q : ℕ → Hom1 Q Q) (n : ℕ)
    (he : sumHom2 (fun i => comp11 (e i) (e (n - i))) (n + 1) = zeroHom2 E E)
    (hq : sumHom2 (fun i => comp11 (q i) (q (n - i))) (n + 1) = zeroHom2 Q Q)
    (ha : sumHom2 (fun i => addHom2 (comp11 (e i) (a (n - i))) (comp11 (a (n - i)) (q i))) (n + 1) =
      zeroHom2 Q E) :
    sumHom2 (fun i => comp11 (upperTriHom1 (e i) (a i) (q i))
      (upperTriHom1 (e (n - i)) (a (n - i)) (q (n - i)))) (n + 1) =
      zeroHom2 (gradedDirectSum E Q) (gradedDirectSum E Q) := by
  apply ext2; intro p x
  have h1 := pw2 he p x.1
  have h2 := pw2 hq p x.2
  have h3 := pw2 ha p x.2
  simp only [sum2, c11, a2, z2, sum_add_distrib] at h1 h2 h3
  rw [sum2, z2]
  apply Prod.ext
  · refine (gfst_sum _ _ _).trans ?_
    show _ = (0 : (E.deg (p + 1 + 1)).Carrier)
    simp only [c11, ut_fst, ut_snd, hadd, sum_add_distrib]
    have r : ∑ i ∈ range (n + 1), (a i (p + 1)).toFun ((q (n - i) p).toFun x.2) =
        ∑ i ∈ range (n + 1), (a (n - i) (p + 1)).toFun ((q i p).toFun x.2) :=
      refl_sum n (fun i j => (a i (p + 1)).toFun ((q j p).toFun x.2))
    linear_combination (norm := abel) h1 + h3 + r
  · refine (gsnd_sum _ _ _).trans ?_
    show _ = (0 : (Q.deg (p + 1 + 1)).Carrier)
    simp only [c11, ut_snd]
    exact h2

theorem ut_zero {E Q : GradedAb} :
    upperTriHom1 (zeroHom1 E E) (zeroHom1 Q E) (zeroHom1 Q Q) =
      zeroHom1 (gradedDirectSum E Q) (gradedDirectSum E Q) := by
  apply ext1; intro p x
  show ((E.deg (p + 1)).add (E.deg (p + 1)).zero (E.deg (p + 1)).zero, (Q.deg (p + 1)).zero) =
    ((E.deg (p + 1)).zero, (Q.deg (p + 1)).zero)
  rw [(E.deg (p + 1)).add_zero]

/-! witnesses -/

theorem wd : witnessComplex.d = zeroHom1 witnessGraded witnessGraded := rfl
theorem wE1 : witnessDefE.d 1 = witnessHom1 0 1 := rfl
theorem wQ1 : witnessDefQ0.d 1 = zeroHom1 witnessGraded witnessGraded := rfl
theorem wC1 : witnessDefQCancel.d 1 = witnessHom1 (-1) 0 := rfl

theorem wh_zero (c0 c1 : Int) (p : Int) (h0 : p ≠ 0) (h1 : p ≠ 1)
    (x : (witnessGraded.deg p).Carrier) : (witnessHom1 c0 c1 p).toFun x = 0 := by
  rcases p with (_ | _ | k) | k
  · exact absurd rfl h0
  · exact absurd rfl h1
  · rfl
  · rfl

theorem d1_zero (C : CochainComplex) (hC : C.d = zeroHom1 C.gr C.gr) (b : Hom1 C.gr C.gr) :
    diff1 C C b = zeroHom2 C.gr C.gr := by
  apply ext2; intro p x
  simp only [diff1, a2, c11, hC, z1, hzero, add_zero, z2]

theorem w_cyc (a : Hom1 witnessGraded witnessGraded) : IsCocycle1 witnessComplex witnessComplex a :=
  d1_zero witnessComplex rfl a

theorem w_not_cob (w : Hom2 witnessGraded witnessGraded) (v : Int)
    (h : (w 0).toFun (1 : Int) = v) (hv : v ≠ 0) :
    ¬ IsCoboundary2 witnessComplex witnessComplex w := by
  rintro ⟨b, hb⟩
  rw [d1_zero witnessComplex rfl b] at hb
  have e := (pw2 hb 0 (1 : Int)).trans h
  change (0 : Int) = v at e
  exact hv e.symm

theorem w_cancel : ob1 witnessDefE.toFormalDef witnessDefQCancel.toFormalDef witnessAlpha =
    zeroHom2 witnessGraded witnessGraded := by
  apply ext2; intro p x
  by_cases h0 : p = 0
  · subst h0
    revert x
    show ∀ x : Int, (1 : Int) * ((1 : Int) * x) + (1 : Int) * ((-1 : Int) * x) = 0
    intro x; ring
  · by_cases h1 : p = 1
    · subst h1; rfl
    · revert x
      show ∀ x : (witnessGraded.deg p).Carrier,
        (witnessHom1 0 1 (p + 1)).toFun ((witnessHom1 1 1 p).toFun x) +
          (witnessHom1 1 1 (p + 1)).toFun ((witnessHom1 (-1) 0 p).toFun x) = 0
      intro x
      rw [wh_zero 1 1 p h0 h1, wh_zero (-1) 0 p h0 h1, hzero, hzero, add_zero]

theorem w_lift : IsPolyExtLift witnessDefE witnessDefQCancel (constPoly1 witnessAlpha) := by
  refine ⟨⟨0, fun m hm => ?_⟩, fun n m _ => ?_⟩
  · have : m ≠ 0 := by omega
    simp only [constPoly1, this, ↓reduceIte]
  · rcases m with _ | k
    · rw [res0]; exact w_cyc _
    · refine (res_const witnessDefE witnessDefQCancel witnessAlpha k).trans ?_
      rcases k with _ | k
      · exact w_cancel
      · apply ext2; intro p x
        revert x
        show ∀ x : (witnessGraded.deg p).Carrier, (zeroHom1 witnessGraded witnessGraded (p + 1)).toFun ((witnessAlpha p).toFun x) +
          (witnessAlpha (p + 1)).toFun ((zeroHom1 witnessGraded witnessGraded p).toFun x) = 0
        intro x
        rw [z1, z1, hzero, add_zero]

theorem curve_h2 (w v : Hom2 curveGraded curveGraded) : w = v := by
  apply ext2; intro p x
  rcases p with k | k
  · rfl
  · have hx : x = 0 := rfl
    simp only [hx, hzero]

end OMA.P_mo_501304

open OMA.P_mo_501304
open Finset
theorem OMA.solution : type_of% @OMA.S_mo_501304.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  -- Part 1
  · intro Q E h
    apply ext2; intro p x
    simp only [diff1, diff0, a2, s1, c11, c10, c01, hsub, dsq, hzero, z2]
    abel
  · intro Q E a
    apply ext3; intro p x
    simp only [diff2, diff1, s3, a2, c12, c21, c11, hadd, dsq, hzero, z3]
    abel
  · intro Q E a b c
    refine ⟨⟨h0zero _ _, ?_⟩, ?_, ?_⟩
    · apply ext1; intro p x
      simp only [s1, diff0, c10, c01, h0z, hzero]
      abel
    · rintro ⟨h, hh⟩
      refine ⟨h0neg h, ?_⟩
      apply ext1; intro p x
      have e := pw1 hh p x
      simp only [s1, diff0, c10, c01, h0n, hneg] at e ⊢
      linear_combination (norm := abel) -e
    · rintro ⟨h, hh⟩ ⟨k, hk⟩
      refine ⟨h0add h k, ?_⟩
      apply ext1; intro p x
      have e1 := pw1 hh p x
      have e2 := pw1 hk p x
      simp only [s1, diff0, c10, c01, h0a, hadd] at e1 e2 ⊢
      linear_combination (norm := abel) e1 + e2
  · intro Q E w u v
    refine ⟨⟨zeroHom1 _ _, ?_⟩, ?_, ?_⟩
    · apply ext2; intro p x
      simp only [s2, diff1, a2, c11, z1, hzero]
      abel
    · rintro ⟨b, hb⟩
      refine ⟨negHom1 b, ?_⟩
      apply ext2; intro p x
      have e := pw2 hb p x
      simp only [s2, diff1, a2, c11, n1, hneg] at e ⊢
      linear_combination (norm := abel) -e
    · rintro ⟨b, hb⟩ ⟨c, hc⟩
      refine ⟨addHom1 b c, ?_⟩
      apply ext2; intro p x
      have e1 := pw2 hb p x
      have e2 := pw2 hc p x
      simp only [s2, diff1, a2, a1, c11, hadd] at e1 e2 ⊢
      linear_combination (norm := abel) e1 + e2
  · intro A B C f f' g g' hf hg
    refine ⟨?_, ?_⟩
    · apply ext3; intro p x
      have e1 := cyc1 hf (p + 1) ((g p).toFun x)
      have e2 := congrArg (f (p + 1 + 1)).toFun (cyc1 hg p x)
      simp only [hadd, hzero] at e2
      simp only [diff2, s3, z3, c12, c21, yoneda11, c11]
      linear_combination (norm := abel) e1 - e2
    · rintro ⟨h, hh⟩ ⟨k, hk⟩
      have hg' := cyc_of_eq hg hk
      refine ⟨subHom1 (comp01 h g') (comp10 f k), ?_⟩
      apply ext2; intro p x
      have E1 := pw1 hh (p + 1) ((g' p).toFun x)
      have E2 := congrArg (f (p + 1)).toFun (pw1 hk p x)
      have E3 := cyc1 hf p ((k p).toFun x)
      have E4 := congrArg (h (p + 1 + 1)).toFun (cyc1 hg' p x)
      simp only [s1, diff0, c10, c01, hsub, hadd, hzero] at E1 E2 E4
      simp only [s2, yoneda11, c11, diff1, a2, s1, c10, c01, hsub]
      linear_combination (norm := abel) E1 + E2 + E3 - E4
  -- Part 2
  · intro E Q DE DQ a0 ha0
    refine ⟨ks_cyc DE, ks_cyc DQ, ob1_cyc DE DQ a0 ha0, fun a0' h => ob1_wd DE DQ a0 a0' h, ?_, ?_⟩
    · rintro ⟨a1, hl⟩
      exact res1 DE DQ _ (hl 1 le_rfl)
    · rintro ⟨b, hb⟩
      refine ⟨negHom1 b, ?_⟩
      intro m hm
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · rw [res0]; exact ha0
      · apply ext2; intro p x
        rw [resap]
        have e := pw2 hb p x
        simp only [diff1, ob1, yoneda11, ksClass, a2, c11] at e
        simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
          ↓reduceIte, Nat.one_ne_zero, DE.d_zero, DQ.d_zero, n1, hneg, z2]
        linear_combination (norm := abel) -e
  · intro E Q DE DQ a n hl
    exact obNext_thm DE DQ a n hl
  · intro E Q DE DQ a0 ha0 hext N
    induction N with
    | zero => exact ⟨fun _ => a0, rfl, base_lift DE DQ a0 ha0⟩
    | succ N ih =>
      obtain ⟨a, h0, hl⟩ := ih
      obtain ⟨b, hb⟩ := hext _ (obNext_cyc DE DQ a N hl)
      exact ⟨updateAt a (N + 1) (negHom1 b), by rw [upd_ne a (N + 1) _ 0 (by omega)]; exact h0,
        ext_step DE DQ a N hl b hb⟩
  · intro E Q DE DQ a0 ha0 s
    refine ⟨fun m => (buildLift DE DQ a0 ha0 s m).1 m, (buildLift DE DQ a0 ha0 s 0).2.1,
      fun n m hm => ?_⟩
    have hag : ∀ j, j ≤ m → (fun m => (buildLift DE DQ a0 ha0 s m).1 m) j =
        (buildLift DE DQ a0 ha0 s n).1 j := by
      intro j hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ n by omega)
      exact (build_agree DE DQ a0 ha0 s j k).symm
    rw [res_congr DE DQ _ _ m hag]
    exact (buildLift DE DQ a0 ha0 s n).2.2 m hm
  -- Part 3
  · intro E Q DE DQ a0 ha0
    refine ⟨⟨⟨max DE.degBound DQ.degBound, fun m hm => ?_⟩, fun k => ?_⟩, rfl, ?_, ?_⟩
    · apply ext2; intro p x
      simp only [deltaPoly, a2, c11, DE.vanish (m + 1) (by omega), DQ.vanish (m + 1) (by omega), z1,
        hzero, add_zero, z2]
    · apply ext3; intro p x
      have hR0 : liftResidual DE.toFormalDef DQ.toFormalDef (constPoly1 a0) 0 = zeroHom2 Q.gr E.gr := by
        rw [res0]; exact ha0
      have h := conv DE.toFormalDef DQ.toFormalDef (constPoly1 a0) (k + 1) p x
      rw [sum_range_succ, Nat.sub_self, hR0] at h
      simp only [z2, hzero, sub_self, add_zero] at h
      simp only [polyDiff2, sum3, s3, c12, c21, z3]
      refine Eq.trans (sum_congr rfl fun i hi => ?_) h
      simp only [mem_range] at hi
      rw [show k + 1 - i = k - i + 1 by omega, res_const]
    · rintro ⟨a, rfl, ⟨B, hB⟩, hl⟩
      refine ⟨fun m => negHom1 (a (m + 1)), ⟨B, fun m hm => ?_⟩, fun k => ?_⟩
      · apply ext1; intro p x
        simp only [n1, hB (m + 1) (by omega), z1, neg_zero]
      · apply ext2; intro p x
        have e := pw2 (hl (k + 1) (k + 1) le_rfl) p x
        rw [res_shift, a2] at e
        rw [pd1_neg DE DQ (fun m => a (m + 1)) k, n2]
        simp only [z2] at e
        linear_combination (norm := abel) -e
    · rintro ⟨b, ⟨B, hB⟩, hb⟩
      refine ⟨fun m => if m = 0 then a0 else negHom1 (b (m - 1)), if_pos rfl,
        ⟨⟨B + 1, fun m hm => ?_⟩, fun n m _ => ?_⟩⟩
      · have hm0 : m ≠ 0 := by omega
        simp only [hm0, ↓reduceIte, hB (m - 1) (by omega)]
        apply ext1; intro p x
        simp only [n1, z1, neg_zero]
      · rcases m with _ | k
        · rw [res0]; exact ha0
        · rw [res_shift]
          apply ext2; intro p x
          simp only [a2, z2, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pd1_neg, hb k, n2,
            neg_add_cancel]
  · rintro E Q DE DQ a ⟨⟨B, hB⟩, hl⟩ ha0
    refine ⟨{ d := fun n => upperTriHom1 (DE.d n) (a n) (DQ.d n),
              d_zero := ?_, mc := fun n => ?_,
              degBound := max B (max DE.degBound DQ.degBound), vanish := fun m hm => ?_ },
      fun n => rfl⟩
    · show upperTriHom1 (DE.d 0) (a 0) (DQ.d 0) = upperTriHom1 E.d (a 0) Q.d
      rw [DE.d_zero, DQ.d_zero]
    · exact ut_mc DE.d a DQ.d n (DE.mc n) (DQ.mc n) (hl n n le_rfl)
    · show upperTriHom1 (DE.d m) (a m) (DQ.d m) = zeroHom1 _ _
      rw [DE.vanish m (by omega), DQ.vanish m (by omega), hB m (by omega)]
      exact ut_zero
  -- Part 4
  · have hnc : ¬ IsCoboundary2 witnessComplex witnessComplex
        (ob1 witnessDefE.toFormalDef witnessDefQ0.toFormalDef witnessAlpha) :=
      w_not_cob _ 1 rfl (by decide)
    refine ⟨w_cyc _, hnc, ?_⟩
    rintro ⟨a, ha0, -, hl⟩
    have := res1 witnessDefE.toFormalDef witnessDefQ0.toFormalDef a (hl 1 1 le_rfl)
    rw [ha0] at this
    exact hnc this
  · exact ⟨w_not_cob _ 1 rfl (by decide), w_not_cob _ (-1) rfl (by decide), w_cancel, w_lift⟩
  · intro DE DQ a0 _
    exact ⟨fun _ => a0, rfl, fun n m _ => curve_h2 _ _⟩
