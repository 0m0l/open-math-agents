import OMAStatements.S_mo_500242

open OMA.S_mo_500242

namespace OMA.P_mo_500242

/-! ### Helper Lemmas for Abelian Groups and Casts -/

lemma ab_add_right_neg (A : AbGroup) (a : A.G) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm]
  exact A.add_left_neg a

lemma ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

lemma ab_neg_neg (A : AbGroup) (a : A.G) : A.neg (A.neg a) = a := by
  have h1 : A.add (A.neg (A.neg a)) (A.add (A.neg a) a) = A.neg (A.neg a) := by
    rw [A.add_left_neg, A.add_zero]
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h1
  exact h1.symm

lemma ab_eq_neg_of_add_eq_zero (A : AbGroup) {x y : A.G} (h : A.add x y = A.zero) :
    y = A.neg x := by
  have h1 : A.add (A.neg x) (A.add x y) = A.neg x := by
    rw [h, A.add_zero]
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h1
  exact h1

lemma ab_neg_add (A : AbGroup) (a b : A.G) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply ab_eq_neg_of_add_eq_zero
  calc A.add (A.add a b) (A.add (A.neg a) (A.neg b))
      = A.add (A.add a (A.add b (A.neg b))) (A.neg a) := by
        rw [A.add_assoc, A.add_assoc, A.add_comm (A.neg a) (A.neg b), ← A.add_assoc b]
    _ = A.add a (A.neg a) := by rw [ab_add_right_neg, A.add_zero]
    _ = A.zero := ab_add_right_neg A a

lemma ab_eq_of_add_neg_eq_zero (A : AbGroup) {x y : A.G}
    (h : A.add x (A.neg y) = A.zero) : x = y := by
  have h1 : A.add (A.add x (A.neg y)) y = y := by
    rw [h, A.zero_add]
  rw [A.add_assoc, A.add_left_neg, A.add_zero] at h1
  exact h1

lemma ab_zero_eq_of_zeroAb {A : AbGroup} (h : A = zeroAb) (x y : A.G) : x = y := by
  subst h
  rfl

lemma ab_eq_zero_of_zeroAb {A : AbGroup} (h : A = zeroAb) (x : A.G) : x = A.zero := by
  exact ab_zero_eq_of_zeroAb h x A.zero

lemma ab_hom_eq_zero_of_inj {A B : AbGroup} (f : AbHom A B)
    (hinj : ∀ x y : A.G, f.toFun x = f.toFun y → x = y)
    {x : A.G} (hx : f.toFun x = B.zero) : x = A.zero := by
  apply hinj
  rw [hx, f.map_zero]

lemma castAb_rfl {F : Int → AbGroup} {q : Int} (h : q = q) (x : (F q).G) :
    castAb h x = x := rfl

lemma castAb_castAb {F : Int → AbGroup} {q1 q2 q3 : Int} (h1 : q1 = q2) (h2 : q2 = q3)
    (x : (F q1).G) : castAb h2 (castAb h1 x) = castAb (h1.trans h2) x := by
  subst h1
  subst h2
  rfl

lemma castAb_zero {F : Int → AbGroup} {q1 q2 : Int} (h : q1 = q2) :
    castAb h (F q1).zero = (F q2).zero := by
  subst h
  rfl

lemma castAb_add {F : Int → AbGroup} {q1 q2 : Int} (h : q1 = q2) (x y : (F q1).G) :
    castAb h ((F q1).add x y) = (F q2).add (castAb h x) (castAb h y) := by
  subst h
  rfl

lemma castAb_neg {F : Int → AbGroup} {q1 q2 : Int} (h : q1 = q2) (x : (F q1).G) :
    castAb h ((F q1).neg x) = (F q2).neg (castAb h x) := by
  subst h
  rfl

lemma castAb_inj {F : Int → AbGroup} {q1 q2 : Int} (h : q1 = q2) {x y : (F q1).G}
    (heq : castAb h x = castAb h y) : x = y := by
  subst h
  exact heq

lemma castAb_eq_iff {F : Int → AbGroup} {q1 q2 : Int} (h : q1 = q2)
    (x : (F q1).G) (y : (F q2).G) :
    castAb h x = y ↔ x = castAb h.symm y := by
  subst h
  rfl

lemma castAb_hom {F G : Int → AbGroup} (f : ∀ q : Int, AbHom (F q) (G q))
    {q1 q2 : Int} (h : q1 = q2) (x : (F q1).G) :
    castAb h ((f q1).toFun x) = (f q2).toFun (castAb h x) := by
  subst h
  rfl

lemma castAb_dv (DC : AugDoubleComplex) (p : Nat) {q1 q2 : Int}
    (h1 : q1 = q2) (h2 : q1 + 1 = q2 + 1) (x : (DC.C p q1).G) :
    castAb h2 ((DC.dv p q1).toFun x) = (DC.dv p q2).toFun (castAb h1 x) := by
  subst h1
  rfl

lemma castAb_eps_shift (DC : AugDoubleComplex) {q1 q2 : Int}
    (h : q1 = q2) (x : (DC.K q1).G) :
    castAb h ((DC.eps q1).toFun x) = (DC.eps q2).toFun (castAb h x) := by
  subst h
  rfl

lemma castAb_dK (DC : AugDoubleComplex) {q1 q2 : Int}
    (h1 : q1 = q2) (h2 : q1 + 1 = q2 + 1) (x : (DC.K q1).G) :
    castAb h2 ((DC.dK q1).toFun x) = (DC.dK q2).toFun (castAb h1 x) := by
  subst h1
  rfl

lemma altSign_zero (A : AbGroup) (p : Nat) : altSign A p A.zero = A.zero := by
  unfold altSign
  split
  · rfl
  · exact ab_neg_zero A

lemma altSign_add (A : AbGroup) (p : Nat) (x y : A.G) :
    altSign A p (A.add x y) = A.add (altSign A p x) (altSign A p y) := by
  unfold altSign
  split
  · rfl
  · exact ab_neg_add A x y

lemma altSign_neg (A : AbGroup) (p : Nat) (x : A.G) :
    altSign A p (A.neg x) = A.neg (altSign A p x) := by
  unfold altSign
  split <;> rfl

lemma altSign_invol (A : AbGroup) (p : Nat) (x : A.G) :
    altSign A p (altSign A p x) = x := by
  unfold altSign
  split
  · rfl
  · exact ab_neg_neg A x

lemma altSign_succ_add (A : AbGroup) (p : Nat) (x : A.G) :
    A.add (altSign A p x) (altSign A (p + 1) x) = A.zero := by
  unfold altSign
  by_cases h : p % 2 = 0
  · have h1 : (p + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
    exact ab_add_right_neg A x
  · have h1 : (p + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1]
    exact A.add_left_neg x

lemma altSign_one (A : AbGroup) (x : A.G) : altSign A 1 x = A.neg x := by
  unfold altSign
  rfl

lemma castAb_altSign {F : Int → AbGroup} {q1 q2 : Int} (h : q1 = q2)
    (p : Nat) (x : (F q1).G) :
    castAb h (altSign (F q1) p x) = altSign (F q2) p (castAb h x) := by
  subst h
  rfl

/-! ### Part 1: Total Complex `TotPi` and Augmentation `augMap` -/

lemma dvTot_zero (DC : AugDoubleComplex) (n : Int) (p : Nat) :
    dvTot DC n p (DC.C p (n - p)).zero = (DC.C p ((n + 1) - p)).zero := by
  unfold dvTot
  rw [(DC.dv p (n - p)).map_zero, castAb_zero]

lemma dvTot_add (DC : AugDoubleComplex) (n : Int) (p : Nat)
    (x y : (DC.C p (n - p)).G) :
    dvTot DC n p ((DC.C p (n - p)).add x y) =
      (DC.C p ((n + 1) - p)).add (dvTot DC n p x) (dvTot DC n p y) := by
  unfold dvTot
  rw [(DC.dv p (n - p)).map_add, castAb_add]

lemma dvTot_neg (DC : AugDoubleComplex) (n : Int) (p : Nat) (x : (DC.C p (n - p)).G) :
    dvTot DC n p ((DC.C p (n - p)).neg x) =
      (DC.C p ((n + 1) - p)).neg (dvTot DC n p x) := by
  unfold dvTot
  rw [(DC.dv p (n - p)).map_neg, castAb_neg]

lemma dhTot_zero (DC : AugDoubleComplex) (n : Int) (p : Nat) :
    dhTot DC n p (DC.C p (n - p)).zero = (DC.C (p + 1) ((n + 1) - (p + 1 : Nat))).zero := by
  unfold dhTot
  rw [(DC.dh p (n - p)).map_zero, castAb_zero]
  rfl

lemma dhTot_add (DC : AugDoubleComplex) (n : Int) (p : Nat)
    (x y : (DC.C p (n - p)).G) :
    dhTot DC n p ((DC.C p (n - p)).add x y) =
      (DC.C (p + 1) ((n + 1) - (p + 1 : Nat))).add (dhTot DC n p x) (dhTot DC n p y) := by
  unfold dhTot
  rw [(DC.dh p (n - p)).map_add, castAb_add]
  rfl

lemma dhTot_neg (DC : AugDoubleComplex) (n : Int) (p : Nat) (x : (DC.C p (n - p)).G) :
    dhTot DC n p ((DC.C p (n - p)).neg x) =
      (DC.C (p + 1) ((n + 1) - (p + 1 : Nat))).neg (dhTot DC n p x) := by
  unfold dhTot
  rw [(DC.dh p (n - p)).map_neg, castAb_neg]
  rfl

lemma dvTot_dvTot (DC : AugDoubleComplex) (n : Int) (p : Nat) (x : (DC.C p (n - p)).G) :
    dvTot DC (n + 1) p (dvTot DC n p x) = (DC.C p ((n + 1 + 1) - p)).zero := by
  unfold dvTot
  have h1 : (n - p) + 1 = (n + 1) - p := by omega
  have h1' : (n - p) + 1 + 1 = (n + 1) - p + 1 := by omega
  rw [← castAb_dv DC p h1 h1' ((DC.dv p (n - p)).toFun x)]
  rw [castAb_castAb, DC.dv_sq, castAb_zero]

lemma dhTot_dhTot (DC : AugDoubleComplex) (n : Int) (p : Nat) (x : (DC.C p (n - p)).G) :
    dhTot DC (n + 1) (p + 1) (dhTot DC n p x) =
      (DC.C (p + 2) ((n + 1 + 1) - (p + 2 : Nat))).zero := by
  unfold dhTot
  have h1 : n - p = (n + 1) - (p + 1 : Nat) := by omega
  rw [← castAb_hom (DC.dh (p + 1)) h1 ((DC.dh p (n - p)).toFun x)]
  rw [castAb_castAb, DC.dh_sq, castAb_zero]
  rfl

lemma dhTot_dvTot (DC : AugDoubleComplex) (n : Int) (p : Nat) (x : (DC.C p (n - p)).G) :
    dhTot DC (n + 1) p (dvTot DC n p x) =
      dvTot DC (n + 1) (p + 1) (dhTot DC n p x) := by
  unfold dhTot dvTot
  have h1 : (n - p) + 1 = (n + 1) - p := by omega
  have h2 : n - p = (n + 1) - (p + 1 : Nat) := by omega
  rw [← castAb_hom (DC.dh p) h1 ((DC.dv p (n - p)).toFun x), castAb_castAb]
  have h2' : (n - p) + 1 = (n + 1) - (p + 1 : Nat) + 1 := by omega
  rw [← castAb_dv DC (p + 1) h2 h2' ((DC.dh p (n - p)).toFun x), castAb_castAb]
  rw [DC.dh_dv]

lemma dhTot_altSign (DC : AugDoubleComplex) (n : Int) (p k : Nat) (x : (DC.C p (n - p)).G) :
    dhTot DC n p (altSign (DC.C p (n - p)) k x) =
      altSign (DC.C (p + 1) ((n + 1) - (p + 1 : Nat))) k (dhTot DC n p x) := by
  unfold altSign
  split
  · rfl
  · exact dhTot_neg DC n p x

lemma dvTot_altSign (DC : AugDoubleComplex) (n : Int) (p k : Nat) (x : (DC.C p (n - p)).G) :
    dvTot DC n p (altSign (DC.C p (n - p)) k x) =
      altSign (DC.C p ((n + 1) - p)) k (dvTot DC n p x) := by
  unfold altSign
  split
  · rfl
  · exact dvTot_neg DC n p x

def totZero (DC : AugDoubleComplex) (n : Int) : TotPiObj DC n :=
  fun p => (DC.C p (n - p)).zero

def totAdd (DC : AugDoubleComplex) (n : Int) (a b : TotPiObj DC n) : TotPiObj DC n :=
  fun p => (DC.C p (n - p)).add (a p) (b p)

def totNeg (DC : AugDoubleComplex) (n : Int) (a : TotPiObj DC n) : TotPiObj DC n :=
  fun p => (DC.C p (n - p)).neg (a p)

def totSub (DC : AugDoubleComplex) (n : Int) (a b : TotPiObj DC n) : TotPiObj DC n :=
  totAdd DC n a (totNeg DC n b)

def castTot (DC : AugDoubleComplex) {n1 n2 : Int} (h : n1 = n2) (a : TotPiObj DC n1) :
    TotPiObj DC n2 :=
  fun p => castAb (by subst h; rfl : n1 - p = n2 - p) (a p)

lemma totPiDiff_zero_idx (DC : AugDoubleComplex) (n : Int) (a : TotPiObj DC n) :
    totPiDiff DC n a 0 = dvTot DC n 0 (a 0) := rfl

lemma totPiDiff_succ_idx (DC : AugDoubleComplex) (n : Int) (a : TotPiObj DC n) (p : Nat) :
    totPiDiff DC n a (p + 1) =
      (DC.C (p + 1) ((n + 1) - (p + 1 : Nat))).add
        (dhTot DC n p (a p))
        (altSign (DC.C (p + 1) ((n + 1) - (p + 1 : Nat))) (p + 1)
          (dvTot DC n (p + 1) (a (p + 1)))) := rfl

lemma augMap_zero (DC : AugDoubleComplex) (n : Int) (x : (DC.K n).G) :
    augMap DC n x 0 = castAb (by omega : n = n - (0 : Nat)) ((DC.eps n).toFun x) := rfl

lemma augMap_succ (DC : AugDoubleComplex) (n : Int) (x : (DC.K n).G) (p : Nat) :
    augMap DC n x (p + 1) = (DC.C (p + 1) (n - (p + 1 : Nat))).zero := rfl

lemma totPiDiff_zero (DC : AugDoubleComplex) (n : Int) (p : Nat) :
    totPiDiff DC n (totZero DC n) p = (DC.C p ((n + 1) - p)).zero := by
  cases p with
  | zero => exact dvTot_zero DC n 0
  | succ p =>
    rw [totPiDiff_succ_idx]
    have h0 : totZero DC n p = (DC.C p (n - p)).zero := rfl
    have h1 : totZero DC n (p + 1) = (DC.C (p + 1) (n - (p + 1 : Nat))).zero := rfl
    rw [h0, h1, dhTot_zero, dvTot_zero, altSign_zero, AbGroup.add_zero]

lemma totPiDiff_add (DC : AugDoubleComplex) (n : Int) (a b : TotPiObj DC n) (p : Nat) :
    totPiDiff DC n (totAdd DC n a b) p =
      (DC.C p ((n + 1) - p)).add (totPiDiff DC n a p) (totPiDiff DC n b p) := by
  cases p with
  | zero => exact dvTot_add DC n 0 (a 0) (b 0)
  | succ p =>
    rw [totPiDiff_succ_idx, totPiDiff_succ_idx, totPiDiff_succ_idx]
    have h0 : totAdd DC n a b p = (DC.C p (n - p)).add (a p) (b p) := rfl
    have h1 : totAdd DC n a b (p + 1) =
        (DC.C (p + 1) (n - (p + 1 : Nat))).add (a (p + 1)) (b (p + 1)) := rfl
    rw [h0, h1, dhTot_add, dvTot_add, altSign_add]
    let A := DC.C (p + 1) ((n + 1) - (p + 1 : Nat))
    let x1 := dhTot DC n p (a p)
    let x2 := dhTot DC n p (b p)
    let y1 := altSign A (p + 1) (dvTot DC n (p + 1) (a (p + 1)))
    let y2 := altSign A (p + 1) (dvTot DC n (p + 1) (b (p + 1)))
    calc A.add (A.add x1 x2) (A.add y1 y2)
        = A.add (A.add x1 (A.add x2 y1)) y2 := by
          rw [A.add_assoc, ← A.add_assoc x2 y1 y2, ← A.add_assoc]
      _ = A.add (A.add x1 (A.add y1 x2)) y2 := by rw [A.add_comm x2 y1]
      _ = A.add (A.add x1 y1) (A.add x2 y2) := by
          rw [← A.add_assoc x1 y1 x2, A.add_assoc]

lemma totPiDiff_neg (DC : AugDoubleComplex) (n : Int) (a : TotPiObj DC n) (p : Nat) :
    totPiDiff DC n (totNeg DC n a) p = (DC.C p ((n + 1) - p)).neg (totPiDiff DC n a p) := by
  cases p with
  | zero => exact dvTot_neg DC n 0 (a 0)
  | succ p =>
    rw [totPiDiff_succ_idx, totPiDiff_succ_idx]
    have h0 : totNeg DC n a p = (DC.C p (n - p)).neg (a p) := rfl
    have h1 : totNeg DC n a (p + 1) = (DC.C (p + 1) (n - (p + 1 : Nat))).neg (a (p + 1)) := rfl
    rw [h0, h1, dhTot_neg, dvTot_neg, altSign_neg, ab_neg_add]

lemma totPiDiff_sub (DC : AugDoubleComplex) (n : Int) (a b : TotPiObj DC n) (p : Nat) :
    totPiDiff DC n (totSub DC n a b) p =
      (DC.C p ((n + 1) - p)).add (totPiDiff DC n a p)
        ((DC.C p ((n + 1) - p)).neg (totPiDiff DC n b p)) := by
  unfold totSub
  rw [totPiDiff_add, totPiDiff_neg]

lemma totPiDiff_castTot (DC : AugDoubleComplex) {n1 n2 : Int} (h : n1 = n2)
    (a : TotPiObj DC n1) (p : Nat) :
    totPiDiff DC n2 (castTot DC h a) p =
      castAb (by subst h; rfl : (n1 + 1) - p = (n2 + 1) - p) (totPiDiff DC n1 a p) := by
  subst h
  rfl

lemma totPiDiff_sq (DC : AugDoubleComplex) (n : Int) (a : TotPiObj DC n) (p : Nat) :
    totPiDiff DC (n + 1) (totPiDiff DC n a) p = (DC.C p ((n + 1 + 1) - p)).zero := by
  cases p with
  | zero =>
    exact dvTot_dvTot DC n 0 (a 0)
  | succ p =>
    cases p with
    | zero =>
      rw [totPiDiff_succ_idx, totPiDiff_zero_idx, totPiDiff_succ_idx]
      rw [dvTot_add, dvTot_altSign, dvTot_dvTot, altSign_zero, AbGroup.add_zero]
      rw [altSign_one, dhTot_dvTot]
      exact ab_add_right_neg _ _
    | succ p =>
      rw [totPiDiff_succ_idx, totPiDiff_succ_idx, totPiDiff_succ_idx]
      rw [dhTot_add, dhTot_altSign, dhTot_dhTot, AbGroup.zero_add]
      rw [dvTot_add, dvTot_altSign, dvTot_dvTot, altSign_zero, AbGroup.add_zero]
      rw [dhTot_dvTot]
      exact altSign_succ_add _ (p + 1) _

lemma totPiDiff_augMap (DC : AugDoubleComplex) (n : Int) (x : (DC.K n).G) (p : Nat) :
    totPiDiff DC n (augMap DC n x) p = augMap DC (n + 1) ((DC.dK n).toFun x) p := by
  cases p with
  | zero =>
    rw [totPiDiff_zero_idx, augMap_zero, augMap_zero]
    unfold dvTot
    have h1 : n = n - (0 : Nat) := by omega
    rw [← castAb_dv DC 0 h1 (by omega) ((DC.eps n).toFun x), castAb_castAb, DC.dv_eps]
  | succ p =>
    cases p with
    | zero =>
      rw [totPiDiff_succ_idx, augMap_zero, augMap_succ, augMap_succ]
      rw [dvTot_zero, altSign_zero, AbGroup.add_zero]
      unfold dhTot
      have h1 : n = n - (0 : Nat) := by omega
      rw [← castAb_hom (DC.dh 0) h1 ((DC.eps n).toFun x), castAb_castAb, DC.dh_eps, castAb_zero]
      rfl
    | succ p =>
      rw [totPiDiff_succ_idx, augMap_succ, augMap_succ, augMap_succ]
      rw [dhTot_zero, dvTot_zero, altSign_zero, AbGroup.add_zero]

/-! ### Parts 2 and 3: Positive Cohomological Descent -/

def singleTot (DC : AugDoubleComplex) (r : Int) (j : Nat) (w : (DC.C j (r - j)).G) :
    TotPiObj DC r := fun p =>
  if hp : p = j then
    hp ▸ w
  else
    (DC.C p (r - p)).zero

lemma singleTot_eq (DC : AugDoubleComplex) (r : Int) (j : Nat) (w : (DC.C j (r - j)).G) :
    singleTot DC r j w j = w := dif_pos rfl

lemma singleTot_ne (DC : AugDoubleComplex) (r : Int) (j p : Nat) (hp : p ≠ j)
    (w : (DC.C j (r - j)).G) :
    singleTot DC r j w p = (DC.C p (r - p)).zero := dif_neg hp

lemma elim_step (DC : AugDoubleComplex) (hEx : IsRowExact DC)
    (m : Int) (b : TotPiObj DC m) (j : Nat)
    (hb_tail : ∀ p : Nat, (j + 1) + 1 ≤ p → b p = (DC.C p (m - p)).zero)
    (hDb : totPiDiff DC m b (j + 2) = (DC.C (j + 2) ((m + 1) - (j + 2 : Nat))).zero) :
    ∃ u : TotPiObj DC (m - 1),
      let b1 := totSub DC m b (castTot DC (by omega : (m - 1) + 1 = m) (totPiDiff DC (m - 1) u))
      (∀ p : Nat, j + 1 ≤ p → b1 p = (DC.C p (m - p)).zero) ∧
      (∀ p : Nat, totPiDiff DC m b1 p = totPiDiff DC m b p) := by
  have hb_j2 : b (j + 2) = (DC.C (j + 2) (m - (j + 2 : Nat))).zero := hb_tail (j + 2) (by omega)
  have hDb_eq : dhTot DC m (j + 1) (b (j + 1)) =
      (DC.C (j + 2) ((m + 1) - (j + 2 : Nat))).zero := by
    have hD := hDb
    rw [totPiDiff_succ_idx] at hD
    rw [hb_j2, dvTot_zero, altSign_zero, AbGroup.add_zero] at hD
    exact hD
  have hdh_zero : (DC.dh (j + 1) (m - (j + 1 : Nat))).toFun (b (j + 1)) =
      (DC.C (j + 2) (m - (j + 1 : Nat))).zero := by
    unfold dhTot at hDb_eq
    exact castAb_inj (by omega : m - (j + 1 : Nat) = (m + 1) - (j + 2 : Nat))
      (by rw [hDb_eq, castAb_zero])
  obtain ⟨w, hw⟩ := (hEx (m - (j + 1 : Nat))).2.2 j (b (j + 1)) hdh_zero
  let w' : (DC.C j ((m - 1) - j)).G :=
    castAb (by omega : m - (j + 1 : Nat) = (m - 1) - j) w
  let u : TotPiObj DC (m - 1) := singleTot DC (m - 1) j w'
  refine ⟨u, ?_, ?_⟩
  · intro p hp
    dsimp [totSub, totAdd, totNeg, castTot]
    by_cases hpj : p = j + 1
    · subst hpj
      have hDu : castAb (by omega : (m - 1) + 1 - (j + 1) = m - (j + 1 : Nat))
          (totPiDiff DC (m - 1) u (j + 1)) = b (j + 1) := by
        rw [totPiDiff_succ_idx]
        have hu_j : u j = w' := singleTot_eq DC (m - 1) j w'
        have hu_j1 : u (j + 1) = (DC.C (j + 1) ((m - 1) - (j + 1 : Nat))).zero :=
          singleTot_ne DC (m - 1) j (j + 1) (by omega) w'
        rw [hu_j1, dvTot_zero, altSign_zero, AbGroup.add_zero, hu_j]
        unfold dhTot
        rw [castAb_castAb]
        have h_hom : castAb (by omega : (m - 1) - j = m - (j + 1 : Nat))
            ((DC.dh j ((m - 1) - j)).toFun w') = (DC.dh j (m - (j + 1 : Nat))).toFun w := by
          dsimp [w']
          rw [← castAb_hom (DC.dh j) (by omega : m - (j + 1 : Nat) = (m - 1) - j) w, castAb_castAb]
          rfl
        rw [h_hom, hw]
      rw [hDu]
      exact ab_add_right_neg _ _
    · have hp_ge : j + 2 ≤ p := by omega
      have hb_p : b p = (DC.C p (m - p)).zero := hb_tail p hp_ge
      obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
      have hu_k1 : u (k + 1) = (DC.C (k + 1) ((m - 1) - (k + 1 : Nat))).zero :=
        singleTot_ne DC (m - 1) j (k + 1) (by omega) w'
      have hu_k2 : u (k + 2) = (DC.C (k + 2) ((m - 1) - (k + 2 : Nat))).zero :=
        singleTot_ne DC (m - 1) j (k + 2) (by omega) w'
      have hDu_p : totPiDiff DC (m - 1) u (k + 2) =
          (DC.C (k + 2) (((m - 1) + 1) - (k + 2 : Nat))).zero := by
        rw [totPiDiff_succ_idx, hu_k1, hu_k2, dhTot_zero, dvTot_zero, altSign_zero, AbGroup.add_zero]
      rw [hb_p, hDu_p, castAb_zero, ab_neg_zero, AbGroup.zero_add]
  · intro p
    rw [totPiDiff_sub, totPiDiff_castTot, totPiDiff_sq, castAb_zero, ab_neg_zero, AbGroup.add_zero]

lemma elim_tail (DC : AugDoubleComplex) (hEx : IsRowExact DC)
    (m : Int) (P : Nat) (b : TotPiObj DC m)
    (hb_tail : ∀ p : Nat, P + 1 ≤ p → b p = (DC.C p (m - p)).zero)
    (hDb : ∀ p : Nat, 2 ≤ p → totPiDiff DC m b p = (DC.C p ((m + 1) - p)).zero) :
    ∃ (b' : TotPiObj DC m) (v : TotPiObj DC (m - 1)),
      (∀ p : Nat, 1 ≤ p → b' p = (DC.C p (m - p)).zero) ∧
      (∀ p : Nat, b p = (DC.C p (m - p)).add (b' p)
        (castAb (by omega : (m - 1) + 1 - p = m - p) (totPiDiff DC (m - 1) v p))) ∧
      (∀ p : Nat, totPiDiff DC m b' p = totPiDiff DC m b p) := by
  induction P generalizing b with
  | zero =>
    refine ⟨b, totZero DC (m - 1), hb_tail, ?_, fun _ => rfl⟩
    intro p
    rw [totPiDiff_zero, castAb_zero, AbGroup.add_zero]
  | succ j ih =>
    have hDb_j2 : totPiDiff DC m b (j + 2) = (DC.C (j + 2) ((m + 1) - (j + 2 : Nat))).zero :=
      hDb (j + 2) (by omega)
    obtain ⟨u, hb1_tail, hDb1⟩ := elim_step DC hEx m b j hb_tail hDb_j2
    let b1 := totSub DC m b (castTot DC (by omega : (m - 1) + 1 = m) (totPiDiff DC (m - 1) u))
    have hDb1' : ∀ p : Nat, 2 ≤ p → totPiDiff DC m b1 p = (DC.C p ((m + 1) - p)).zero := by
      intro p hp
      rw [hDb1 p]
      exact hDb p hp
    obtain ⟨b', v1, hb'_tail, hb1_eq, hDb'⟩ := ih b1 hb1_tail hDb1'
    refine ⟨b', totAdd DC (m - 1) v1 u, hb'_tail, ?_, ?_⟩
    · intro p
      have h1 := hb1_eq p
      dsimp [b1, totSub, totAdd, totNeg, castTot] at h1
      rw [totPiDiff_add, castAb_add]
      let A := DC.C p (m - p)
      let dv1 := castAb (by omega : (m - 1) + 1 - p = m - p) (totPiDiff DC (m - 1) v1 p)
      let du := castAb (by omega : (m - 1) + 1 - p = m - p) (totPiDiff DC (m - 1) u p)
      have h1' : A.add (b p) (A.neg du) = A.add (b' p) dv1 := h1
      calc b p = A.add (A.add (b p) (A.neg du)) du := by
            rw [A.add_assoc, A.add_left_neg, A.add_zero]
        _ = A.add (A.add (b' p) dv1) du := by rw [h1']
        _ = A.add (b' p) (A.add dv1 du) := A.add_assoc _ _ _
    · intro p
      rw [hDb' p, hDb1 p]

lemma qiso_of_bound (DC : AugDoubleComplex) (hEx : IsRowExact DC)
    (hVan : ∀ m : Int, ∃ P : Nat, ∀ p : Nat, P + 1 ≤ p →
      ∀ x : (DC.C p (m - p)).G, x = (DC.C p (m - p)).zero) :
    IsQuasiIsoOnH DC := by
  intro n
  constructor
  · intro x _hx ⟨b, hDb⟩
    obtain ⟨P, hP⟩ := hVan (n - 1)
    have hb_tail : ∀ p : Nat, P + 1 ≤ p → b p = (DC.C p ((n - 1) - p)).zero :=
      fun p hp => hP p hp (b p)
    have hDb_2 : ∀ p : Nat, 2 ≤ p →
        totPiDiff DC (n - 1) b p = (DC.C p (((n - 1) + 1) - p)).zero := by
      intro p hp
      have h_eq := hDb p
      have haug : augMap DC n x p = (DC.C p (n - p)).zero := by
        cases p with
        | zero => omega
        | succ _ => rfl
      rw [haug] at h_eq
      exact castAb_inj (by omega : (n - 1) + 1 - p = n - p) (by rw [h_eq, castAb_zero])
    obtain ⟨b', _v, hb'_tail, _hb_eq, hDb'⟩ := elim_tail DC hEx (n - 1) P b hb_tail hDb_2
    have hDb'_1 : totPiDiff DC (n - 1) b' 1 = (DC.C 1 (((n - 1) + 1) - 1)).zero := by
      rw [hDb' 1]
      have h1 := hDb 1
      dsimp [augMap] at h1
      exact castAb_inj (by omega : (n - 1) + 1 - 1 = n - 1) (by rw [h1, castAb_zero])
    have hdh0 : (DC.dh 0 (n - 1)).toFun (castAb (by omega : (n - 1) - (0 : Nat) = n - 1) (b' 0)) =
        (DC.C 1 (n - 1)).zero := by
      have hD := hDb'_1
      dsimp [totPiDiff] at hD
      have hz1 : dvTot DC (n - 1) 1 (b' 1) = (DC.C 1 ((n - 1) + 1 - 1)).zero := by
        rw [hb'_tail 1 (by omega), dvTot_zero]
        rfl
      rw [hz1, altSign_zero, AbGroup.add_zero] at hD
      unfold dhTot at hD
      have h0 : (DC.dh 0 ((n - 1) - (0 : Nat))).toFun (b' 0) =
          (DC.C 1 ((n - 1) - (0 : Nat))).zero :=
        castAb_inj (by omega : (n - 1) - (0 : Nat) = ((n - 1) + 1) - (1 : Nat))
          (by rw [hD, castAb_zero]; rfl)
      rw [← castAb_hom (DC.dh 0) (by omega : (n - 1) - (0 : Nat) = n - 1) (b' 0)]
      rw [h0, castAb_zero]
    obtain ⟨y, hy⟩ := (hEx (n - 1)).2.1 _ hdh0
    refine ⟨y, ?_⟩
    have hDb'_0 : castAb (by omega : (n - 1) + 1 - (0 : Nat) = n - (0 : Nat))
        (totPiDiff DC (n - 1) b' 0) = augMap DC n x 0 := by
      rw [hDb' 0, hDb 0]
    dsimp [totPiDiff, augMap, dvTot] at hDb'_0
    have hy' : (DC.eps (n - 1)).toFun y =
        castAb (by omega : (n - 1) - (0 : Nat) = n - 1) (b' 0) := hy
    have hy'' : b' 0 = castAb (by omega : n - 1 = (n - 1) - (0 : Nat)) ((DC.eps (n - 1)).toFun y) := by
      rw [hy', castAb_castAb]
      rfl
    rw [hy''] at hDb'_0
    have hdv_eps : castAb (by omega : (n - 1) + 1 - 0 = n - 0)
        (castAb (by omega : ((n - 1) - 0) + 1 = (n - 1) + 1 - 0)
          ((DC.dv 0 ((n - 1) - 0)).toFun
            (castAb (by omega : n - 1 = (n - 1) - 0) ((DC.eps (n - 1)).toFun y)))) =
        castAb (by omega : n = n - 0) ((DC.eps n).toFun (castAb (by omega : (n - 1) + 1 = n) ((DC.dK (n - 1)).toFun y))) := by
      rw [castAb_castAb]
      rw [← castAb_dv DC 0 (by omega : n - 1 = (n - 1) - 0) (by omega : (n - 1) + 1 = ((n - 1) - 0) + 1)]
      rw [castAb_castAb, DC.dv_eps]
      rw [← castAb_eps_shift DC (by omega : (n - 1) + 1 = n), castAb_castAb]
    rw [hdv_eps] at hDb'_0
    have heps_eq : (DC.eps n).toFun (castAb (by omega : (n - 1) + 1 = n) ((DC.dK (n - 1)).toFun y)) =
        (DC.eps n).toFun x :=
      castAb_inj (by omega : n = n - 0) hDb'_0
    exact (hEx n).1 _ _ heps_eq
  · intro a hDa
    obtain ⟨P, hP⟩ := hVan n
    have ha_tail : ∀ p : Nat, P + 1 ≤ p → a p = (DC.C p (n - p)).zero :=
      fun p hp => hP p hp (a p)
    have hDa_2 : ∀ p : Nat, 2 ≤ p → totPiDiff DC n a p = (DC.C p ((n + 1) - p)).zero :=
      fun p _ => hDa p
    obtain ⟨a', b, ha'_tail, ha_eq, hDa'⟩ := elim_tail DC hEx n P a ha_tail hDa_2
    have hDa'_1 : totPiDiff DC n a' 1 = (DC.C 1 ((n + 1) - 1)).zero := by
      rw [hDa' 1]
      exact hDa 1
    have hdh0 : (DC.dh 0 n).toFun (castAb (by omega : n - (0 : Nat) = n) (a' 0)) =
        (DC.C 1 n).zero := by
      have hD := hDa'_1
      dsimp [totPiDiff] at hD
      have hz1 : dvTot DC n 1 (a' 1) = (DC.C 1 (n + 1 - 1)).zero := by
        rw [ha'_tail 1 (by omega), dvTot_zero]
        rfl
      rw [hz1, altSign_zero, AbGroup.add_zero] at hD
      unfold dhTot at hD
      have h0 : (DC.dh 0 (n - (0 : Nat))).toFun (a' 0) = (DC.C 1 (n - (0 : Nat))).zero :=
        castAb_inj (by omega : n - (0 : Nat) = (n + 1) - (1 : Nat)) (by rw [hD, castAb_zero]; rfl)
      rw [← castAb_hom (DC.dh 0) (by omega : n - (0 : Nat) = n) (a' 0)]
      rw [h0, castAb_zero]
    obtain ⟨x, hx⟩ := (hEx n).2.1 _ hdh0
    refine ⟨x, b, ?_, ?_⟩
    · have hDa'_0 : totPiDiff DC n a' 0 = (DC.C 0 ((n + 1) - 0)).zero := by
        rw [hDa' 0]
        exact hDa 0
      dsimp [totPiDiff, dvTot] at hDa'_0
      have ha'0 : a' 0 = castAb (by omega : n = n - (0 : Nat)) ((DC.eps n).toFun x) := by
        rw [hx, castAb_castAb]
        rfl
      rw [ha'0] at hDa'_0
      rw [← castAb_dv DC 0 (by omega : n = n - 0) (by omega : n + 1 = (n - 0) + 1)] at hDa'_0
      rw [castAb_castAb, DC.dv_eps] at hDa'_0
      have heps0 : (DC.eps (n + 1)).toFun ((DC.dK n).toFun x) = (DC.C 0 (n + 1)).zero :=
        castAb_inj (by omega : n + 1 = (n + 1) - 0) (by rw [hDa'_0, castAb_zero])
      exact ab_hom_eq_zero_of_inj (DC.eps (n + 1)) (hEx (n + 1)).1 heps0
    · intro p
      have hp := ha_eq p
      have ha'_aug : a' p = augMap DC n x p := by
        cases p with
        | zero =>
          dsimp [augMap]
          rw [hx, castAb_castAb]
          rfl
        | succ k =>
          dsimp [augMap]
          exact ha'_tail (k + 1) (by omega)
      rw [← ha'_aug]
      exact hp

lemma descent_bounded_below (DC : AugDoubleComplex)
    (hEx : IsRowExact DC) (hBB : IsBoundedBelow DC) : IsQuasiIsoOnH DC := by
  apply qiso_of_bound DC hEx
  obtain ⟨q0, hq0⟩ := hBB
  intro m
  refine ⟨(m - q0).toNat, ?_⟩
  intro p hp x
  apply hq0 p (m - p)
  omega

lemma descent_finite_horiz (DC : AugDoubleComplex)
    (hEx : IsRowExact DC) (hFH : HasFiniteHorizDim DC) : IsQuasiIsoOnH DC := by
  apply qiso_of_bound DC hEx
  obtain ⟨N, hN⟩ := hFH
  intro m
  refine ⟨N, ?_⟩
  intro p hp x
  apply hN p (m - p)
  omega

/-! ### Part 4 & 5a: Staircase Counterexample and Truncations -/

def idAbHom {A B : AbGroup} (h1 : A = intAb) (h2 : B = intAb) : AbHom A B :=
  h1 ▸ h2 ▸ idIntHom

lemma idAbHom_inj {A B : AbGroup} (h1 : A = intAb) (h2 : B = intAb)
    {x y : A.G} (heq : (idAbHom h1 h2).toFun x = (idAbHom h1 h2).toFun y) :
    x = y := by
  subst h1
  subst h2
  exact heq

lemma idAbHom_surj {A B : AbGroup} (h1 : A = intAb) (h2 : B = intAb) (z : B.G) :
    ∃ x : A.G, (idAbHom h1 h2).toFun x = z := by
  subst h1
  subst h2
  exact ⟨z, rfl⟩

lemma castAb_idAbHom_surj {F : Int → AbGroup} {q1 q2 : Int}
    (hq : q1 + 1 = q2) (h1 : F q1 = intAb) (h2 : F (q1 + 1) = intAb) (z : (F q2).G) :
    ∃ w : (F q1).G, castAb hq ((idAbHom h1 h2).toFun w) = z := by
  subst hq
  exact idAbHom_surj h1 h2 z

lemma stairK_zeroAb {q : Int} (hq : q ≠ 0) : stairK q = zeroAb := by
  rw [stairK, if_neg hq]

lemma stairCObj_zeroAb (bound : Option Nat) (p : Nat) (q : Int)
    (h : ¬ ((q = -(p : Int) ∨ q = -(p : Int) - 1) ∧ inBound bound q = true)) :
    stairCObj bound p q = zeroAb := by
  rw [stairCObj, if_neg h]

lemma stairEps_eq_idAbHom (bound : Option Nat) (q : Int) (hq : q = 0) :
    ∃ (h1 : stairK q = intAb) (h2 : stairCObj bound 0 q = intAb),
      stairEps bound q = idAbHom h1 h2 := by
  have h1 : stairK q = intAb := by rw [stairK, if_pos hq]
  have h2 : stairCObj bound 0 q = intAb := by
    have hb : inBound bound q = true := by
      cases bound with
      | none => rfl
      | some m => simp only [inBound, decide_eq_true_eq]; omega
    rw [stairCObj, if_pos ⟨Or.inl (by omega), hb⟩]
  refine ⟨h1, h2, ?_⟩
  rw [stairEps, dif_pos hq]
  rfl

lemma stairDh_eq_idAbHom (bound : Option Nat) (p : Nat) (q : Int)
    (h : q = -(p : Int) - 1 ∧ inBound bound q = true) :
    ∃ (h1 : stairCObj bound p q = intAb) (h2 : stairCObj bound (p + 1) q = intAb),
      stairDh bound p q = idAbHom h1 h2 := by
  have h1 : stairCObj bound p q = intAb := by
    rw [stairCObj, if_pos ⟨Or.inr h.1, h.2⟩]
  have h2 : stairCObj bound (p + 1) q = intAb := by
    rw [stairCObj, if_pos ⟨Or.inl (by omega), h.2⟩]
  refine ⟨h1, h2, ?_⟩
  rw [stairDh, dif_pos h]
  rfl

lemma stairDv_eq_idAbHom (bound : Option Nat) (p : Nat) (q : Int)
    (h : q = -(p : Int) - 1 ∧ inBound bound q = true) :
    ∃ (h1 : stairCObj bound p q = intAb) (h2 : stairCObj bound p (q + 1) = intAb),
      stairDv bound p q = idAbHom h1 h2 := by
  have h1 : stairCObj bound p q = intAb := by
    rw [stairCObj, if_pos ⟨Or.inr h.1, h.2⟩]
  have h2 : stairCObj bound p (q + 1) = intAb := by
    have hb : inBound bound (q + 1) = true := by
      cases bound with
      | none => rfl
      | some m =>
        have hm := h.2
        simp only [inBound, decide_eq_true_eq] at hm ⊢
        omega
    rw [stairCObj, if_pos ⟨Or.inl (by omega), hb⟩]
  refine ⟨h1, h2, ?_⟩
  rw [stairDv, dif_pos h]
  rfl

lemma mkStaircaseDC_isRowExact (bound : Option Nat) : IsRowExact (mkStaircaseDC bound) := by
  intro q
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hq : q = 0
    · obtain ⟨h1, h2, heq⟩ := stairEps_eq_idAbHom bound q hq
      change (stairEps bound q).toFun x = (stairEps bound q).toFun y at hxy
      rw [heq] at hxy
      exact idAbHom_inj h1 h2 hxy
    · exact ab_zero_eq_of_zeroAb (stairK_zeroAb hq) x y
  · intro z hz
    by_cases hq0 : q = 0
    · obtain ⟨h1, h2, heq⟩ := stairEps_eq_idAbHom bound q hq0
      change ∃ x, (stairEps bound q).toFun x = z
      rw [heq]
      exact idAbHom_surj h1 h2 z
    · by_cases hq1 : q = -(0 : Nat) - 1 ∧ inBound bound q = true
      · obtain ⟨h1, h2, heq⟩ := stairDh_eq_idAbHom bound 0 q hq1
        change (stairDh bound 0 q).toFun z = (stairCObj bound 1 q).zero at hz
        rw [heq] at hz
        have hz0 : z = (stairCObj bound 0 q).zero :=
          ab_hom_eq_zero_of_inj _ (fun _ _ h => idAbHom_inj h1 h2 h) hz
        refine ⟨((mkStaircaseDC bound).K q).zero, ?_⟩
        rw [((mkStaircaseDC bound).eps q).map_zero, hz0]
        rfl
      · have hC0 : stairCObj bound 0 q = zeroAb := by
          apply stairCObj_zeroAb
          intro ⟨hlor, hb⟩
          rcases hlor with h | h
          · exact hq0 (by omega)
          · exact hq1 ⟨h, hb⟩
        refine ⟨(stairK q).zero, ?_⟩
        exact ab_zero_eq_of_zeroAb hC0 _ z
  · intro p z hz
    by_cases h1 : q = -(p : Int) - 1 ∧ inBound bound q = true
    · obtain ⟨e1, e2, heq⟩ := stairDh_eq_idAbHom bound p q h1
      change ∃ w, (stairDh bound p q).toFun w = z
      rw [heq]
      exact idAbHom_surj e1 e2 z
    · by_cases h2 : q = -((p + 1 : Nat) : Int) - 1 ∧ inBound bound q = true
      · obtain ⟨e1, e2, heq⟩ := stairDh_eq_idAbHom bound (p + 1) q h2
        change (stairDh bound (p + 1) q).toFun z = (stairCObj bound (p + 2) q).zero at hz
        rw [heq] at hz
        have hz0 : z = (stairCObj bound (p + 1) q).zero :=
          ab_hom_eq_zero_of_inj _ (fun _ _ h => idAbHom_inj e1 e2 h) hz
        refine ⟨((mkStaircaseDC bound).C p q).zero, ?_⟩
        rw [((mkStaircaseDC bound).dh p q).map_zero, hz0]
        rfl
      · have hC0 : stairCObj bound (p + 1) q = zeroAb := by
          apply stairCObj_zeroAb
          intro ⟨hlor, hb⟩
          rcases hlor with h | h
          · exact h1 ⟨by omega, hb⟩
          · exact h2 ⟨h, hb⟩
        refine ⟨(stairCObj bound p q).zero, ?_⟩
        exact ab_zero_eq_of_zeroAb hC0 _ z

lemma staircaseDC_col_exact (p : Nat) (q : Int) (z : (staircaseDC.C p q).G)
    (hz : (staircaseDC.dv p q).toFun z = (staircaseDC.C p (q + 1)).zero) :
    ∃ w : (staircaseDC.C p (q - 1)).G,
      castAb (by omega : (q - 1) + 1 = q) ((staircaseDC.dv p (q - 1)).toFun w) = z := by
  by_cases hq1 : q = -(p : Int)
  · have hcond : q - 1 = -(p : Int) - 1 ∧ inBound none (q - 1) = true := ⟨by omega, rfl⟩
    obtain ⟨e1, e2, heq⟩ := stairDv_eq_idAbHom none p (q - 1) hcond
    change ∃ w, castAb (by omega : (q - 1) + 1 = q) ((stairDv none p (q - 1)).toFun w) = z
    rw [heq]
    exact castAb_idAbHom_surj (q1 := q - 1) (q2 := q) (by omega) e1 e2 z
  · by_cases hq2 : q = -(p : Int) - 1
    · have hcond : q = -(p : Int) - 1 ∧ inBound none q = true := ⟨hq2, rfl⟩
      obtain ⟨e1, e2, heq⟩ := stairDv_eq_idAbHom none p q hcond
      change (stairDv none p q).toFun z = (stairCObj none p (q + 1)).zero at hz
      rw [heq] at hz
      have hz0 : z = (staircaseDC.C p q).zero :=
        ab_hom_eq_zero_of_inj _ (fun _ _ h => idAbHom_inj e1 e2 h) hz
      refine ⟨(staircaseDC.C p (q - 1)).zero, ?_⟩
      rw [(staircaseDC.dv p (q - 1)).map_zero, castAb_zero, hz0]
    · have hC0 : stairCObj none p q = zeroAb := by
        apply stairCObj_zeroAb
        intro ⟨hlor, _⟩
        rcases hlor with h | h
        · exact hq1 h
        · exact hq2 h
      refine ⟨(staircaseDC.C p (q - 1)).zero, ?_⟩
      exact ab_zero_eq_of_zeroAb hC0 _ z

def toInt {A : AbGroup} (h : A = intAb) (x : A.G) : Int :=
  cast (by rw [h]; rfl) x

def ofInt {A : AbGroup} (h : A = intAb) (k : Int) : A.G :=
  cast (by rw [h]; rfl) k

lemma toInt_ofInt {A : AbGroup} (h : A = intAb) (k : Int) : toInt h (ofInt h k) = k := by
  subst h
  rfl

lemma toInt_inj {A : AbGroup} (h : A = intAb) {x y : A.G} (heq : toInt h x = toInt h y) :
    x = y := by
  subst h
  exact heq

lemma toInt_zero {A : AbGroup} (h : A = intAb) : toInt h A.zero = 0 := by
  subst h
  rfl

lemma toInt_add {A : AbGroup} (h : A = intAb) (x y : A.G) :
    toInt h (A.add x y) = toInt h x + toInt h y := by
  subst h
  rfl

lemma toInt_altSign {A : AbGroup} (h : A = intAb) (p : Nat) (x : A.G) :
    toInt h (altSign A p x) = if p % 2 = 0 then toInt h x else - toInt h x := by
  subst h
  rfl

lemma toInt_castAb {F : Int → AbGroup} {q1 q2 : Int} (hq : q1 = q2)
    (h1 : F q1 = intAb) (h2 : F q2 = intAb) (x : (F q1).G) :
    toInt h2 (castAb hq x) = toInt h1 x := by
  subst hq
  rfl

lemma toInt_idAbHom {A B : AbGroup} (h1 : A = intAb) (h2 : B = intAb) (x : A.G) :
    toInt h2 ((idAbHom h1 h2).toFun x) = toInt h1 x := by
  subst h1
  subst h2
  rfl

lemma stairC_m1 (p : Nat) : staircaseDC.C p (-1 - (p : Int)) = intAb := by
  dsimp [staircaseDC, mkStaircaseDC, stairCObj]
  rw [if_pos ⟨Or.inr (by omega), rfl⟩]

lemma stairC_0 (p : Nat) : staircaseDC.C p ((0 : Int) - (p : Int)) = intAb := by
  dsimp [staircaseDC, mkStaircaseDC, stairCObj]
  rw [if_pos ⟨Or.inl (by omega), rfl⟩]

lemma stairC_m1_1 (p : Nat) : staircaseDC.C p ((-1 + 1 : Int) - (p : Int)) = intAb := by
  dsimp [staircaseDC, mkStaircaseDC, stairCObj]
  rw [if_pos ⟨Or.inl (by omega), rfl⟩]

lemma toInt_stair_dvTot_m1 (p : Nat) (x : (staircaseDC.C p (-1 - (p : Int))).G) :
    toInt (stairC_m1_1 p) (dvTot staircaseDC (-1) p x) = toInt (stairC_m1 p) x := by
  unfold dvTot
  have hmid : staircaseDC.C p ((-1 - (p : Int)) + 1) = intAb := by
    dsimp [staircaseDC, mkStaircaseDC, stairCObj]
    rw [if_pos ⟨Or.inl (by omega), rfl⟩]
  rw [toInt_castAb (by omega : (-1 - (p : Int)) + 1 = (-1 + 1 : Int) - (p : Int)) hmid (stairC_m1_1 p)]
  change toInt hmid ((stairDv none p (-1 - (p : Int))).toFun x) = toInt (stairC_m1 p) x
  have hcond : -1 - (p : Int) = -(p : Int) - 1 ∧ inBound none (-1 - (p : Int)) = true := ⟨by omega, rfl⟩
  obtain ⟨e1, e2, heq⟩ := stairDv_eq_idAbHom none p (-1 - (p : Int)) hcond
  rw [heq]
  exact toInt_idAbHom e1 e2 x

lemma toInt_stair_dhTot_m1 (p : Nat) (x : (staircaseDC.C p (-1 - (p : Int))).G) :
    toInt (stairC_m1_1 (p + 1)) (dhTot staircaseDC (-1) p x) = toInt (stairC_m1 p) x := by
  unfold dhTot
  have hmid : staircaseDC.C (p + 1) (-1 - (p : Int)) = intAb := by
    dsimp [staircaseDC, mkStaircaseDC, stairCObj]
    rw [if_pos ⟨Or.inl (by omega), rfl⟩]
  rw [toInt_castAb (by omega : -1 - (p : Int) = (-1 + 1 : Int) - (p + 1 : Nat)) hmid (stairC_m1_1 (p + 1))]
  change toInt hmid ((stairDh none p (-1 - (p : Int))).toFun x) = toInt (stairC_m1 p) x
  have hcond : -1 - (p : Int) = -(p : Int) - 1 ∧ inBound none (-1 - (p : Int)) = true := ⟨by omega, rfl⟩
  obtain ⟨e1, e2, heq⟩ := stairDh_eq_idAbHom none p (-1 - (p : Int)) hcond
  rw [heq]
  exact toInt_idAbHom e1 e2 x

lemma toInt_stair_diff_m1_zero (b : TotPiObj staircaseDC (-1)) :
    toInt (stairC_m1_1 0) (totPiDiff staircaseDC (-1) b 0) =
      toInt (stairC_m1 0) (b 0) := by
  dsimp [totPiDiff]
  exact toInt_stair_dvTot_m1 0 (b 0)

lemma toInt_stair_diff_m1_succ (b : TotPiObj staircaseDC (-1)) (p : Nat) :
    toInt (stairC_m1_1 (p + 1)) (totPiDiff staircaseDC (-1) b (p + 1)) =
      toInt (stairC_m1 p) (b p) +
        (if (p + 1) % 2 = 0 then toInt (stairC_m1 (p + 1)) (b (p + 1))
         else - toInt (stairC_m1 (p + 1)) (b (p + 1))) := by
  unfold totPiDiff
  rw [toInt_add]
  rw [toInt_stair_dhTot_m1 p (b p)]
  rw [toInt_altSign]
  rw [toInt_stair_dvTot_m1 (p + 1) (b (p + 1))]

def solveSeq (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | p + 1 =>
    if (p + 1) % 2 = 0 then f (p + 1) - solveSeq f p
    else -(f (p + 1) - solveSeq f p)

lemma solveSeq_spec (f : Nat → Int) (p : Nat) :
    solveSeq f p +
      (if (p + 1) % 2 = 0 then solveSeq f (p + 1) else - solveSeq f (p + 1)) = f (p + 1) := by
  dsimp [solveSeq]
  split <;> omega

lemma staircaseDC_totPi_acyclic (n : Int) (a : TotPiObj staircaseDC n)
    (ha : ∀ p : Nat, totPiDiff staircaseDC n a p = (staircaseDC.C p ((n + 1) - p)).zero) :
    ∃ b : TotPiObj staircaseDC (n - 1),
      ∀ p : Nat,
        castAb (by omega : (n - 1) + 1 - p = n - p) (totPiDiff staircaseDC (n - 1) b p) = a p := by
  by_cases hn0 : n = 0
  · subst hn0
    let f : Nat → Int := fun k => toInt (stairC_0 k) (a k)
    let b : TotPiObj staircaseDC ((0 : Int) - 1) := fun p =>
      castAb (by omega : (-1 : Int) - (p : Int) = ((0 : Int) - 1) - (p : Int))
        (ofInt (stairC_m1 p) (solveSeq f p))
    refine ⟨b, ?_⟩
    intro p
    let b1 : TotPiObj staircaseDC (-1) := fun k => ofInt (stairC_m1 k) (solveSeq f k)
    have hb_eq : b = castTot staircaseDC (by omega : (-1 : Int) = (0 : Int) - 1) b1 := by
      funext k
      rfl
    rw [hb_eq, totPiDiff_castTot, castAb_castAb]
    apply toInt_inj (stairC_0 p)
    rw [toInt_castAb (by omega : (-1 + 1 : Int) - (p : Int) = (0 : Int) - (p : Int))
      (stairC_m1_1 p) (stairC_0 p)]
    cases p with
    | zero =>
      rw [toInt_stair_diff_m1_zero]
      dsimp [b1]
      rw [toInt_ofInt]
      rfl
    | succ p =>
      rw [toInt_stair_diff_m1_succ]
      dsimp [b1]
      rw [toInt_ofInt, toInt_ofInt]
      exact solveSeq_spec f p
  · by_cases hn1 : n = -1
    · subst hn1
      have ha_zero : ∀ p : Nat, toInt (stairC_m1 p) (a p) = 0 := by
        intro p
        induction p with
        | zero =>
          have h0 := ha 0
          have h0' := congrArg (toInt (stairC_m1_1 0)) h0
          rw [toInt_stair_diff_m1_zero, toInt_zero] at h0'
          exact h0'
        | succ p ih =>
          have hp := ha (p + 1)
          have hp' := congrArg (toInt (stairC_m1_1 (p + 1))) hp
          rw [toInt_stair_diff_m1_succ, ih, toInt_zero] at hp'
          split at hp' <;> omega
      refine ⟨totZero staircaseDC ((-1 : Int) - 1), ?_⟩
      intro p
      rw [totPiDiff_zero, castAb_zero]
      apply toInt_inj (stairC_m1 p)
      rw [toInt_zero, ha_zero p]
    · refine ⟨totZero staircaseDC (n - 1), ?_⟩
      intro p
      have hC0 : staircaseDC.C p (n - p) = zeroAb := by
        dsimp [staircaseDC, mkStaircaseDC]
        apply stairCObj_zeroAb
        intro ⟨hlor, _⟩
        rcases hlor with h | h
        · exact hn0 (by omega)
        · exact hn1 (by omega)
      exact ab_zero_eq_of_zeroAb hC0 _ _

lemma staircaseDC_not_qiso : ¬ IsQuasiIsoOnH staircaseDC := by
  intro hQ
  have hInj := (hQ 0).1
  have hK0 : staircaseDC.K 0 = intAb := rfl
  let x : (staircaseDC.K 0).G := ofInt hK0 1
  have hx_cyc : (staircaseDC.dK 0).toFun x = (staircaseDC.K (0 + 1)).zero := rfl
  have h_acyc := staircaseDC_totPi_acyclic 0 (augMap staircaseDC 0 x)
    (fun p => by
      rw [totPiDiff_augMap]
      have hdK : (staircaseDC.dK 0).toFun x = (staircaseDC.K 1).zero := rfl
      rw [hdK]
      cases p with
      | zero =>
        dsimp [augMap]
        rw [(staircaseDC.eps 1).map_zero, castAb_zero]
      | succ _ => rfl)
  obtain ⟨y, hy⟩ := hInj x hx_cyc h_acyc
  have hK_m1 : staircaseDC.K ((0 : Int) - 1) = zeroAb := by
    dsimp [staircaseDC, mkStaircaseDC]
    exact stairK_zeroAb (by omega)
  have hy_zero : y = (staircaseDC.K ((0 : Int) - 1)).zero :=
    ab_eq_zero_of_zeroAb hK_m1 y
  have hx_zero : x = (staircaseDC.K 0).zero := by
    rw [← hy, hy_zero, (staircaseDC.dK ((0 : Int) - 1)).map_zero, castAb_zero]
  have h10 : (1 : Int) = 0 := by
    have h := congrArg (toInt hK0) hx_zero
    dsimp [x] at h
    rw [toInt_ofInt, toInt_zero] at h
    exact h
  omega

lemma truncRow_isRowExact (m : Nat) : IsRowExact (truncRow m) :=
  mkStaircaseDC_isRowExact (some m)

lemma truncRow_isBoundedBelow (m : Nat) : IsBoundedBelow (truncRow m) := by
  refine ⟨-(m : Int), ?_⟩
  intro p q hq x
  have hC0 : (truncRow m).C p q = zeroAb := by
    dsimp [truncRow, mkStaircaseDC]
    apply stairCObj_zeroAb
    intro ⟨_, hb⟩
    dsimp [inBound] at hb
    rw [decide_eq_true_eq] at hb
    omega
  exact ab_eq_zero_of_zeroAb hC0 x

lemma truncRow_isQuasiIsoOnH (m : Nat) : IsQuasiIsoOnH (truncRow m) :=
  descent_bounded_below (truncRow m) (truncRow_isRowExact m) (truncRow_isBoundedBelow m)

/-! ### Part 5b: `doubleTower` (`lim = 0` and `lim^1 ≠ 0`) -/

lemma nat_lt_two_pow (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
    omega

lemma pow_tower_zero (base : Nat) (hbase : 2 ≤ base) (f : Nat → Int)
    (hf : ∀ n : Nat, f n = (base : Int) * f (n + 1)) : ∀ n : Nat, f n = 0 := by
  have hpow : ∀ k n : Nat, f n = ((base ^ k : Nat) : Int) * f (n + k) := by
    intro k
    induction k with
    | zero =>
      intro n
      simp
    | succ k ih =>
      intro n
      rw [ih n, hf (n + k)]
      have h_exp : ((base ^ (k + 1) : Nat) : Int) = ((base ^ k : Nat) : Int) * (base : Int) := by
        rw [Nat.pow_succ]
        omega
      rw [h_exp, Int.mul_assoc]
      congr 2
  intro n
  let k := (f n).natAbs + 1
  have hk := hpow k n
  have h2k : 2 ^ k ≤ base ^ k := Nat.pow_le_pow_left hbase k
  have hk_lt : (f n).natAbs < base ^ k :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt (nat_lt_two_pow k))) h2k
  by_cases hz : f (n + k) = 0
  · rw [hz, Int.mul_zero] at hk
    exact hk
  · have h1 : 1 ≤ (f (n + k)).natAbs := Nat.pos_of_ne_zero (fun h => hz (Int.natAbs_eq_zero.mp h))
    have hmul : (f n).natAbs = base ^ k * (f (n + k)).natAbs := by
      have habs := congrArg Int.natAbs hk
      rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
      exact habs
    have hge : base ^ k ≤ (f n).natAbs := by
      rw [hmul]
      exact Nat.le_mul_of_pos_right (base ^ k) h1
    omega

lemma doubleTower_inj (a : ∀ n : Nat, (doubleTower.A n).G)
    (ha : ∀ n, milnorDelta doubleTower a n = (doubleTower.A n).zero) :
    ∀ n, a n = (doubleTower.A n).zero := by
  apply pow_tower_zero 2 (by decide) a
  intro n
  have hn := ha n
  dsimp [milnorDelta, doubleTower, intAb] at hn
  omega

lemma doubleTower_not_surj :
    ∃ b : ∀ n : Nat, (doubleTower.A n).G,
      ∀ a : ∀ n : Nat, (doubleTower.A n).G,
        ∃ n, milnorDelta doubleTower a n ≠ b n := by
  let b : ∀ n : Nat, Int := fun n => if n % 2 = 0 then 1 else 0
  refine ⟨b, ?_⟩
  intro a
  let a' : Nat → Int := a
  by_cases h : ∀ n, milnorDelta doubleTower a n = b n
  · exfalso
    let c : Nat → Int := fun n => 3 * a' (2 * n) + 1
    have hc : ∀ n : Nat, c n = (4 : Int) * c (n + 1) := by
      intro n
      have h0 := h (2 * n)
      have h1 := h (2 * n + 1)
      dsimp [milnorDelta, doubleTower, intAb, b] at h0 h1
      have hm0 : (2 * n) % 2 = 0 := by omega
      have hm1 : (2 * n + 1) % 2 ≠ 0 := by omega
      rw [if_pos hm0] at h0
      rw [if_neg hm1] at h1
      have ha_eq : a (2 * n + 1 + 1) = a (2 * (n + 1)) := congrArg a (by omega)
      rw [ha_eq] at h1
      dsimp [c, a']
      omega
    have hc0 := pow_tower_zero 4 (by decide) c hc 0
    dsimp [c, a'] at hc0
    have ha0 : 3 * a' 0 + 1 = 0 := hc0
    omega
  · by_cases h' : ∃ n, milnorDelta doubleTower a n ≠ b n
    · exact h'
    · exfalso
      apply h
      intro n
      by_cases hn : milnorDelta doubleTower a n = b n
      · exact hn
      · exact False.elim (h' ⟨n, hn⟩)

end OMA.P_mo_500242

theorem OMA.solution : type_of% @OMA.S_mo_500242.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun DC n a p => OMA.P_mo_500242.totPiDiff_sq DC n a p
  · exact fun DC n x p => OMA.P_mo_500242.totPiDiff_augMap DC n x p
  · exact fun DC hEx hBB => OMA.P_mo_500242.descent_bounded_below DC hEx hBB
  · exact fun DC hEx hFH => OMA.P_mo_500242.descent_finite_horiz DC hEx hFH
  · exact OMA.P_mo_500242.mkStaircaseDC_isRowExact none
  · exact fun p q z hz => OMA.P_mo_500242.staircaseDC_col_exact p q z hz
  · exact fun n a ha => OMA.P_mo_500242.staircaseDC_totPi_acyclic n a ha
  · exact OMA.P_mo_500242.staircaseDC_not_qiso
  · exact fun m => ⟨OMA.P_mo_500242.truncRow_isRowExact m, OMA.P_mo_500242.truncRow_isQuasiIsoOnH m⟩
  · exact ⟨OMA.P_mo_500242.doubleTower_inj, OMA.P_mo_500242.doubleTower_not_surj⟩
