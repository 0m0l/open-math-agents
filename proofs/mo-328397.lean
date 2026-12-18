import OMAStatements.S_mo_328397

namespace OMA.S_mo_328397

/-! ## Section 1: Exact Rational Field ℚ and Rational-Complex Field ℚ[i] -/

private theorem qrat_mk_eq {a c : Int} {b d : Nat} (hb : 0 < b) (hd : 0 < d)
    (h : a * Int.ofNat d = c * Int.ofNat b) :
    QRat.mk a b hb = QRat.mk c d hd :=
  Quotient.sound h

private theorem qrat_eq_iff {a c : Int} {b d : Nat} (hb : 0 < b) (hd : 0 < d) :
    QRat.mk a b hb = QRat.mk c d hd ↔ a * Int.ofNat d = c * Int.ofNat b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

private theorem qrat_add_comm (x y : QRat) : QRat.add x y = QRat.add y x := by
  refine Quotient.inductionOn₂ x y fun p q => ?_
  apply qrat_mk_eq
  show (p.num * Int.ofNat q.den + q.num * Int.ofNat p.den) * Int.ofNat (q.den * p.den) =
    (q.num * Int.ofNat p.den + p.num * Int.ofNat q.den) * Int.ofNat (p.den * q.den)
  rw [Int.add_comm, Nat.mul_comm q.den p.den]

private theorem qrat_add_assoc (x y z : QRat) :
    QRat.add (QRat.add x y) z = QRat.add x (QRat.add y z) := by
  refine Quotient.inductionOn₃ x y z fun p q r => ?_
  apply qrat_mk_eq
  show ((p.num * Int.ofNat q.den + q.num * Int.ofNat p.den) * Int.ofNat r.den +
      r.num * Int.ofNat (p.den * q.den)) * Int.ofNat (p.den * (q.den * r.den)) =
    (p.num * Int.ofNat (q.den * r.den) +
      (q.num * Int.ofNat r.den + r.num * Int.ofNat q.den) * Int.ofNat p.den) *
      Int.ofNat (p.den * q.den * r.den)
  have h1 : Int.ofNat (p.den * q.den) = Int.ofNat p.den * Int.ofNat q.den := rfl
  have h2 : Int.ofNat (q.den * r.den) = Int.ofNat q.den * Int.ofNat r.den := rfl
  rw [Nat.mul_assoc p.den q.den r.den]
  congr 1
  rw [h1, h2, Int.add_mul, Int.add_mul, Int.add_assoc]
  congr 1
  · rw [Int.mul_assoc]
  · congr 1
    · rw [Int.mul_assoc, Int.mul_comm (Int.ofNat p.den) (Int.ofNat r.den), ← Int.mul_assoc]
    · rw [Int.mul_assoc, Int.mul_comm (Int.ofNat p.den) (Int.ofNat q.den), ← Int.mul_assoc]

private theorem qrat_zero_add (x : QRat) : QRat.add QRat.zero x = x := by
  refine Quotient.inductionOn x fun p => ?_
  apply qrat_mk_eq
  show (0 * Int.ofNat p.den + p.num * Int.ofNat 1) * Int.ofNat p.den =
    p.num * Int.ofNat (1 * p.den)
  simp [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]

private theorem qrat_add_zero (x : QRat) : QRat.add x QRat.zero = x := by
  rw [qrat_add_comm, qrat_zero_add]

private theorem qrat_add_neg (x : QRat) : QRat.add x (QRat.neg x) = QRat.zero := by
  refine Quotient.inductionOn x fun p => ?_
  apply qrat_mk_eq
  show (p.num * Int.ofNat p.den + (-p.num) * Int.ofNat p.den) * Int.ofNat 1 =
    0 * Int.ofNat (p.den * p.den)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

private theorem qrat_neg_add (x : QRat) : QRat.add (QRat.neg x) x = QRat.zero := by
  rw [qrat_add_comm, qrat_add_neg]

private theorem qrat_neg_zero : QRat.neg QRat.zero = QRat.zero := by
  apply qrat_mk_eq; decide

private theorem qrat_neg_neg (x : QRat) : QRat.neg (QRat.neg x) = x := by
  refine Quotient.inductionOn x fun p => ?_
  apply qrat_mk_eq
  show (- -p.num) * Int.ofNat p.den = p.num * Int.ofNat p.den
  rw [Int.neg_neg]

private theorem qrat_neg_add_distrib (x y : QRat) :
    QRat.neg (QRat.add x y) = QRat.add (QRat.neg x) (QRat.neg y) := by
  refine Quotient.inductionOn₂ x y fun p q => ?_
  apply qrat_mk_eq
  show (-(p.num * Int.ofNat q.den + q.num * Int.ofNat p.den)) * Int.ofNat (p.den * q.den) =
    ((-p.num) * Int.ofNat q.den + (-q.num) * Int.ofNat p.den) * Int.ofNat (p.den * q.den)
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

private theorem qrat_mul_comm (x y : QRat) : QRat.mul x y = QRat.mul y x := by
  refine Quotient.inductionOn₂ x y fun p q => ?_
  apply qrat_mk_eq
  show (p.num * q.num) * Int.ofNat (q.den * p.den) = (q.num * p.num) * Int.ofNat (p.den * q.den)
  rw [Int.mul_comm p.num q.num, Nat.mul_comm q.den p.den]

private theorem qrat_mul_assoc (x y z : QRat) :
    QRat.mul (QRat.mul x y) z = QRat.mul x (QRat.mul y z) := by
  refine Quotient.inductionOn₃ x y z fun p q r => ?_
  apply qrat_mk_eq
  show (p.num * q.num * r.num) * Int.ofNat (p.den * (q.den * r.den)) =
    (p.num * (q.num * r.num)) * Int.ofNat (p.den * q.den * r.den)
  rw [Int.mul_assoc p.num q.num r.num, Nat.mul_assoc p.den q.den r.den]

private theorem qrat_one_mul (x : QRat) : QRat.mul QRat.one x = x := by
  refine Quotient.inductionOn x fun p => ?_
  apply qrat_mk_eq
  show (1 * p.num) * Int.ofNat p.den = p.num * Int.ofNat (1 * p.den)
  simp [Int.one_mul, Nat.one_mul]

private theorem qrat_mul_one (x : QRat) : QRat.mul x QRat.one = x := by
  rw [qrat_mul_comm, qrat_one_mul]

private theorem qrat_zero_mul (x : QRat) : QRat.mul QRat.zero x = QRat.zero := by
  refine Quotient.inductionOn x fun p => ?_
  apply qrat_mk_eq
  show (0 * p.num) * Int.ofNat 1 = 0 * Int.ofNat (1 * p.den)
  simp [Int.zero_mul]

private theorem qrat_mul_zero (x : QRat) : QRat.mul x QRat.zero = QRat.zero := by
  rw [qrat_mul_comm, qrat_zero_mul]

private theorem qrat_left_distrib (x y z : QRat) :
    QRat.mul x (QRat.add y z) = QRat.add (QRat.mul x y) (QRat.mul x z) := by
  refine Quotient.inductionOn₃ x y z fun p q r => ?_
  apply qrat_mk_eq
  show (p.num * (q.num * Int.ofNat r.den + r.num * Int.ofNat q.den)) *
      Int.ofNat (p.den * q.den * (p.den * r.den)) =
    (p.num * q.num * Int.ofNat (p.den * r.den) + p.num * r.num * Int.ofNat (p.den * q.den)) *
      Int.ofNat (p.den * (q.den * r.den))
  have h1 : Int.ofNat (p.den * q.den * (p.den * r.den)) =
      Int.ofNat p.den * Int.ofNat q.den * (Int.ofNat p.den * Int.ofNat r.den) := rfl
  have h2 : Int.ofNat (p.den * r.den) = Int.ofNat p.den * Int.ofNat r.den := rfl
  have h3 : Int.ofNat (p.den * q.den) = Int.ofNat p.den * Int.ofNat q.den := rfl
  have h4 : Int.ofNat (p.den * (q.den * r.den)) =
      Int.ofNat p.den * (Int.ofNat q.den * Int.ofNat r.den) := rfl
  rw [h1, h2, h3, h4, Int.mul_add, Int.add_mul, Int.add_mul]
  congr 1
  · simp only [Int.mul_assoc, Int.mul_left_comm]
  · simp only [Int.mul_assoc, Int.mul_left_comm]

private theorem qrat_right_distrib (x y z : QRat) :
    QRat.mul (QRat.add x y) z = QRat.add (QRat.mul x z) (QRat.mul y z) := by
  rw [qrat_mul_comm, qrat_left_distrib, qrat_mul_comm z x, qrat_mul_comm z y]

private theorem qrat_neg_mul (x y : QRat) : QRat.mul (QRat.neg x) y = QRat.neg (QRat.mul x y) := by
  refine Quotient.inductionOn₂ x y fun p q => ?_
  apply qrat_mk_eq
  show ((-p.num) * q.num) * Int.ofNat (p.den * q.den) =
    (-(p.num * q.num)) * Int.ofNat (p.den * q.den)
  rw [Int.neg_mul]

private theorem qrat_mul_neg (x y : QRat) : QRat.mul x (QRat.neg y) = QRat.neg (QRat.mul x y) := by
  rw [qrat_mul_comm, qrat_neg_mul, qrat_mul_comm]

private theorem qrat_le_refl (x : QRat) : QRat.le x x := by
  refine Quotient.inductionOn x fun p => Int.le_refl _

private theorem qrat_le_trans {x y z : QRat} (h1 : QRat.le x y) (h2 : QRat.le y z) :
    QRat.le x z := by
  refine Quotient.inductionOn₃ x y z (fun p q r h1 h2 => ?_) h1 h2
  change p.num * Int.ofNat q.den ≤ q.num * Int.ofNat p.den at h1
  change q.num * Int.ofNat r.den ≤ r.num * Int.ofNat q.den at h2
  change p.num * Int.ofNat r.den ≤ r.num * Int.ofNat p.den
  have hp : (0 : Int) < Int.ofNat p.den := Int.ofNat_lt.mpr p.den_pos
  have hq : (0 : Int) < Int.ofNat q.den := Int.ofNat_lt.mpr q.den_pos
  have hr : (0 : Int) < Int.ofNat r.den := Int.ofNat_lt.mpr r.den_pos
  have hm1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hr)
  have hm2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hp)
  have hmid : q.num * Int.ofNat p.den * Int.ofNat r.den =
      q.num * Int.ofNat r.den * Int.ofNat p.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat p.den), ← Int.mul_assoc]
  rw [hmid] at hm1
  have htr := Int.le_trans hm1 hm2
  have hL : p.num * Int.ofNat q.den * Int.ofNat r.den =
      p.num * Int.ofNat r.den * Int.ofNat q.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat q.den), ← Int.mul_assoc]
  have hR : r.num * Int.ofNat q.den * Int.ofNat p.den =
      r.num * Int.ofNat p.den * Int.ofNat q.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat q.den), ← Int.mul_assoc]
  rw [hL, hR] at htr
  exact Int.le_of_mul_le_mul_right htr hq

private theorem qrat_le_antisymm {x y : QRat} (h1 : QRat.le x y) (h2 : QRat.le y x) : x = y := by
  refine Quotient.inductionOn₂ x y (fun p q h1 h2 => ?_) h1 h2
  exact qrat_mk_eq p.den_pos q.den_pos (Int.le_antisymm h1 h2)

private theorem qrat_le_total (x y : QRat) : QRat.le x y ∨ QRat.le y x := by
  refine Quotient.inductionOn₂ x y fun p q => Int.le_total _ _

private theorem qrat_add_le_add_left {x y : QRat} (z : QRat) (h : QRat.le x y) :
    QRat.le (QRat.add z x) (QRat.add z y) := by
  refine Quotient.inductionOn₃ x y z (fun p q r h => ?_) h
  change p.num * Int.ofNat q.den ≤ q.num * Int.ofNat p.den at h
  change (r.num * Int.ofNat p.den + p.num * Int.ofNat r.den) * Int.ofNat (r.den * q.den) ≤
    (r.num * Int.ofNat q.den + q.num * Int.ofNat r.den) * Int.ofNat (r.den * p.den)
  have h1 : Int.ofNat (r.den * q.den) = Int.ofNat r.den * Int.ofNat q.den := rfl
  have h2 : Int.ofNat (r.den * p.den) = Int.ofNat r.den * Int.ofNat p.den := rfl
  rw [h1, h2, Int.add_mul, Int.add_mul]
  have heq : r.num * Int.ofNat p.den * (Int.ofNat r.den * Int.ofNat q.den) =
      r.num * Int.ofNat q.den * (Int.ofNat r.den * Int.ofNat p.den) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [heq]
  apply Int.add_le_add_left
  have hr : (0 : Int) ≤ Int.ofNat r.den * Int.ofNat r.den :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hm := Int.mul_le_mul_of_nonneg_right h hr
  have hL : p.num * Int.ofNat q.den * (Int.ofNat r.den * Int.ofNat r.den) =
      p.num * Int.ofNat r.den * (Int.ofNat r.den * Int.ofNat q.den) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hR : q.num * Int.ofNat p.den * (Int.ofNat r.den * Int.ofNat r.den) =
      q.num * Int.ofNat r.den * (Int.ofNat r.den * Int.ofNat p.den) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hL, hR] at hm
  exact hm

private theorem qrat_add_le_add {a b c d : QRat} (h1 : QRat.le a b) (h2 : QRat.le c d) :
    QRat.le (QRat.add a c) (QRat.add b d) := by
  have h3 := qrat_add_le_add_left a h2
  have h4 := qrat_add_le_add_left d h1
  rw [qrat_add_comm d a, qrat_add_comm d b] at h4
  exact qrat_le_trans h3 h4

private theorem qrat_le_of_sub_nonneg {x y : QRat} (h : QRat.le QRat.zero (QRat.add y (QRat.neg x))) :
    QRat.le x y := by
  have h1 := qrat_add_le_add_left x h
  rw [qrat_add_zero, qrat_add_comm y (QRat.neg x), ← qrat_add_assoc, qrat_add_neg, qrat_zero_add] at h1
  exact h1

private theorem qrat_sub_nonneg_of_le {x y : QRat} (h : QRat.le x y) :
    QRat.le QRat.zero (QRat.add y (QRat.neg x)) := by
  have h1 := qrat_add_le_add_left (QRat.neg x) h
  rw [qrat_neg_add, qrat_add_comm (QRat.neg x) y] at h1
  exact h1

private theorem qrat_mul_nonneg {x y : QRat} (hx : QRat.le QRat.zero x) (hy : QRat.le QRat.zero y) :
    QRat.le QRat.zero (QRat.mul x y) := by
  refine Quotient.inductionOn₂ x y (fun p q hx hy => ?_) hx hy
  change (0 : Int) * Int.ofNat p.den ≤ p.num * (1 : Int) at hx
  change (0 : Int) * Int.ofNat q.den ≤ q.num * (1 : Int) at hy
  change (0 : Int) * Int.ofNat (p.den * q.den) ≤ (p.num * q.num) * (1 : Int)
  simp only [Int.zero_mul, Int.mul_one] at hx hy ⊢
  exact Int.mul_nonneg hx hy

private theorem qrat_mul_le_mul_of_nonneg_left {x y z : QRat}
    (hz : QRat.le QRat.zero z) (h : QRat.le x y) :
    QRat.le (QRat.mul z x) (QRat.mul z y) := by
  have hs := qrat_sub_nonneg_of_le h
  have hm := qrat_mul_nonneg hz hs
  rw [qrat_left_distrib, qrat_mul_neg] at hm
  exact qrat_le_of_sub_nonneg hm

private theorem qrat_mul_le_mul_of_nonneg_right {x y z : QRat}
    (hz : QRat.le QRat.zero z) (h : QRat.le x y) :
    QRat.le (QRat.mul x z) (QRat.mul y z) := by
  rw [qrat_mul_comm x z, qrat_mul_comm y z]
  exact qrat_mul_le_mul_of_nonneg_left hz h

private theorem qrat_sq_nonneg (x : QRat) : QRat.le QRat.zero (QRat.mul x x) := by
  rcases qrat_le_total QRat.zero x with h | h
  · exact qrat_mul_nonneg h h
  · have hn : QRat.le QRat.zero (QRat.neg x) := by
      have h1 := qrat_sub_nonneg_of_le h
      rw [qrat_zero_add] at h1
      exact h1
    have hm := qrat_mul_nonneg hn hn
    rw [qrat_neg_mul, qrat_mul_neg, qrat_neg_neg] at hm
    exact hm

private def qratDecEq (x y : QRat) : Decidable (x = y) :=
  Quotient.recOnSubsingleton₂ x y fun p q =>
    if h : p.num * Int.ofNat q.den = q.num * Int.ofNat p.den then
      isTrue (Quotient.sound h)
    else
      isFalse (fun heq => h (Quotient.exact heq))

private def qratDecLe (x y : QRat) : Decidable (QRat.le x y) :=
  Quotient.recOnSubsingleton₂ x y fun p q =>
    if h : p.num * Int.ofNat q.den ≤ q.num * Int.ofNat p.den then
      isTrue h
    else
      isFalse h

private def qratInv (x : QRat) : QRat :=
  Quotient.liftOn x
    (fun p =>
      if h : p.num = 0 then QRat.zero
      else if hp : 0 < p.num then
        QRat.mk (Int.ofNat p.den) p.num.natAbs (Int.natAbs_pos.mpr h)
      else
        QRat.mk (-(Int.ofNat p.den)) p.num.natAbs (Int.natAbs_pos.mpr h))
    fun p q heq => by
      have hp_den : (0 : Int) < Int.ofNat p.den := Int.ofNat_lt.mpr p.den_pos
      have hq_den : (0 : Int) < Int.ofNat q.den := Int.ofNat_lt.mpr q.den_pos
      have hzero_iff : p.num = 0 ↔ q.num = 0 := by
        constructor
        · intro hp0
          have h1 : q.num * Int.ofNat p.den = 0 := by
            rw [← heq, hp0, Int.zero_mul]
          exact (Int.mul_eq_zero.mp h1).resolve_right (Int.ne_of_gt hp_den)
        · intro hq0
          have h1 : p.num * Int.ofNat q.den = 0 := by
            rw [heq, hq0, Int.zero_mul]
          exact (Int.mul_eq_zero.mp h1).resolve_right (Int.ne_of_gt hq_den)
      by_cases hp0 : p.num = 0
      · have hq0 := hzero_iff.mp hp0
        simp [hp0, hq0]
      · have hq0 : q.num ≠ 0 := fun hc => hp0 (hzero_iff.mpr hc)
        have hpos_iff : 0 < p.num ↔ 0 < q.num := by
          constructor
          · intro hp_pos
            have hmul : 0 < q.num * Int.ofNat p.den := by
              rw [← heq]; exact Int.mul_pos hp_pos hq_den
            rcases Int.lt_trichotomy 0 q.num with hlt | heq0 | hgt
            · exact hlt
            · exfalso; exact hq0 heq0.symm
            · exfalso
              have hle : q.num * Int.ofNat p.den ≤ 0 :=
                Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt hgt) (Int.le_of_lt hp_den)
              exact Int.not_lt.mpr hle hmul
          · intro hq_pos
            have hmul : 0 < p.num * Int.ofNat q.den := by
              rw [heq]; exact Int.mul_pos hq_pos hp_den
            rcases Int.lt_trichotomy 0 p.num with hlt | heq0 | hgt
            · exact hlt
            · exfalso; exact hp0 heq0.symm
            · exfalso
              have hle : p.num * Int.ofNat q.den ≤ 0 :=
                Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt hgt) (Int.le_of_lt hq_den)
              exact Int.not_lt.mpr hle hmul
        by_cases hpp : 0 < p.num
        · have hqp := hpos_iff.mp hpp
          simp only [hp0, hq0, hpp, hqp, ↓reduceDIte]
          apply qrat_mk_eq
          have habs_p : Int.ofNat p.num.natAbs = p.num := Int.natAbs_of_nonneg (Int.le_of_lt hpp)
          have habs_q : Int.ofNat q.num.natAbs = q.num := Int.natAbs_of_nonneg (Int.le_of_lt hqp)
          rw [habs_p, habs_q, Int.mul_comm (Int.ofNat p.den), Int.mul_comm (Int.ofNat q.den)]
          exact heq.symm
        · have hqp : ¬ (0 < q.num) := fun hc => hpp (hpos_iff.mpr hc)
          simp only [hp0, hq0, hpp, hqp, ↓reduceDIte]
          apply qrat_mk_eq
          have hpn : p.num ≤ 0 := by omega
          have hqn : q.num ≤ 0 := by omega
          have habs_p : Int.ofNat p.num.natAbs = -p.num := Int.ofNat_natAbs_of_nonpos hpn
          have habs_q : Int.ofNat q.num.natAbs = -q.num := Int.ofNat_natAbs_of_nonpos hqn
          rw [habs_p, habs_q, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
              Int.neg_neg, Int.neg_neg, Int.mul_comm (Int.ofNat p.den),
              Int.mul_comm (Int.ofNat q.den)]
          exact heq.symm

private theorem qrat_mul_inv {x : QRat} (hx : x ≠ QRat.zero) :
    QRat.mul x (qratInv x) = QRat.one := by
  refine Quotient.inductionOn x (fun p hx => ?_) hx
  have hp0 : p.num ≠ 0 := by
    intro h0
    apply hx
    apply qrat_mk_eq
    simp [h0]
  change QRat.mul (QRat.mk p.num p.den p.den_pos)
    (if h : p.num = 0 then QRat.zero
     else if hp : 0 < p.num then
       QRat.mk (Int.ofNat p.den) p.num.natAbs (Int.natAbs_pos.mpr h)
     else
       QRat.mk (-(Int.ofNat p.den)) p.num.natAbs (Int.natAbs_pos.mpr h)) = QRat.one
  by_cases hpp : 0 < p.num
  · simp only [hp0, hpp, ↓reduceDIte]
    apply qrat_mk_eq
    show (p.num * Int.ofNat p.den) * (1 : Int) = 1 * Int.ofNat (p.den * p.num.natAbs)
    have habs : Int.ofNat p.num.natAbs = p.num := Int.natAbs_of_nonneg (Int.le_of_lt hpp)
    have hm : Int.ofNat (p.den * p.num.natAbs) = Int.ofNat p.den * Int.ofNat p.num.natAbs := rfl
    rw [hm, habs, Int.mul_one, Int.one_mul, Int.mul_comm]
  · simp only [hp0, hpp, ↓reduceDIte]
    apply qrat_mk_eq
    show (p.num * (-(Int.ofNat p.den))) * (1 : Int) = 1 * Int.ofNat (p.den * p.num.natAbs)
    have hpn : p.num ≤ 0 := by omega
    have habs : Int.ofNat p.num.natAbs = -p.num := Int.ofNat_natAbs_of_nonpos hpn
    have hm : Int.ofNat (p.den * p.num.natAbs) = Int.ofNat p.den * Int.ofNat p.num.natAbs := rfl
    rw [hm, habs, Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]

private theorem qrat_inv_mul {x : QRat} (hx : x ≠ QRat.zero) :
    QRat.mul (qratInv x) x = QRat.one := by
  rw [qrat_mul_comm, qrat_mul_inv hx]

private theorem qrat_zero_lt_one : QRat.lt QRat.zero QRat.one := by
  refine ⟨?_, ?_⟩
  · change (0 : Int) * 1 ≤ 1 * 1; decide
  · intro h
    have h1 : (0 : Int) * Int.ofNat 1 = 1 * Int.ofNat 1 :=
      (qrat_eq_iff Nat.zero_lt_one Nat.zero_lt_one).mp h
    cases h1

private theorem qrat_inv_pos {x : QRat} (hx : QRat.lt QRat.zero x) :
    QRat.lt QRat.zero (qratInv x) := by
  have hne : x ≠ QRat.zero := fun h => hx.2 h.symm
  have hprod : QRat.mul x (qratInv x) = QRat.one := qrat_mul_inv hne
  have hinv_ne : qratInv x ≠ QRat.zero := by
    intro h0
    rw [h0, qrat_mul_zero] at hprod
    exact qrat_zero_lt_one.2 hprod
  refine ⟨?_, hinv_ne.symm⟩
  rcases qrat_le_total QRat.zero (qratInv x) with h | h
  · exact h
  · exfalso
    have hle := qrat_mul_le_mul_of_nonneg_left hx.1 h
    rw [hprod, qrat_mul_zero] at hle
    exact qrat_zero_lt_one.2 (qrat_le_antisymm qrat_zero_lt_one.1 hle)

private theorem qrat_add_pos_of_pos_of_nonneg {x y : QRat}
    (hx : QRat.lt QRat.zero x) (hy : QRat.le QRat.zero y) :
    QRat.lt QRat.zero (QRat.add x y) := by
  have hle : QRat.le x (QRat.add x y) := by
    have h := qrat_add_le_add_left x hy
    rw [qrat_add_zero] at h
    exact h
  refine ⟨qrat_le_trans hx.1 hle, ?_⟩
  intro h0
  rw [← h0] at hle
  exact hx.2 (qrat_le_antisymm hx.1 hle)

private theorem qrat_sq_eq_zero {x : QRat} (h : QRat.mul x x = QRat.zero) : x = QRat.zero := by
  by_cases hx : x = QRat.zero
  · exact hx
  · exfalso
    have h1 := congrArg (QRat.mul (qratInv x)) h
    rw [← qrat_mul_assoc, qrat_inv_mul hx, qrat_one_mul, qrat_mul_zero] at h1
    exact hx h1

private def qratHalf : QRat := QRat.mk 1 2 (Nat.succ_pos 1)

private theorem qrat_half_pos : QRat.lt QRat.zero qratHalf := by
  refine ⟨?_, ?_⟩
  · change (0 : Int) * 2 ≤ 1 * 1; decide
  · intro h
    have h1 : (0 : Int) * Int.ofNat 2 = 1 * Int.ofNat 1 :=
      (qrat_eq_iff Nat.zero_lt_one (Nat.succ_pos 1)).mp h
    cases h1

private def qratMax (x y : QRat) : QRat :=
  match qratDecLe x y with
  | isTrue _ => y
  | isFalse _ => x

private theorem qrat_le_max_left (x y : QRat) : QRat.le x (qratMax x y) := by
  unfold qratMax
  cases qratDecLe x y with
  | isTrue h => exact h
  | isFalse _ => exact qrat_le_refl x

private theorem qrat_le_max_right (x y : QRat) : QRat.le y (qratMax x y) := by
  unfold qratMax
  cases qratDecLe x y with
  | isTrue _ => exact qrat_le_refl y
  | isFalse h => exact (qrat_le_total x y).resolve_left h

private theorem qrat_max_le {x y z : QRat} (hx : QRat.le x z) (hy : QRat.le y z) :
    QRat.le (qratMax x y) z := by
  unfold qratMax
  cases qratDecLe x y with
  | isTrue _ => exact hy
  | isFalse _ => exact hx

/-! ### QComplex Arithmetic -/

private theorem qc_ext {z w : QComplex} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; cases hr; cases hi; rfl

private def qcNeg (z : QComplex) : QComplex := ⟨QRat.neg z.re, QRat.neg z.im⟩

private def qcNormSq (z : QComplex) : QRat :=
  QRat.add (QRat.mul z.re z.re) (QRat.mul z.im z.im)

private theorem qc_add_comm (z w : QComplex) : QComplex.add z w = QComplex.add w z :=
  qc_ext (qrat_add_comm _ _) (qrat_add_comm _ _)

private theorem qc_add_assoc (a b c : QComplex) :
    QComplex.add (QComplex.add a b) c = QComplex.add a (QComplex.add b c) :=
  qc_ext (qrat_add_assoc _ _ _) (qrat_add_assoc _ _ _)

private theorem qc_zero_add (z : QComplex) : QComplex.add QComplex.zero z = z :=
  qc_ext (qrat_zero_add _) (qrat_zero_add _)

private theorem qc_add_zero (z : QComplex) : QComplex.add z QComplex.zero = z :=
  qc_ext (qrat_add_zero _) (qrat_add_zero _)

private theorem qc_add_neg (z : QComplex) : QComplex.add z (qcNeg z) = QComplex.zero :=
  qc_ext (qrat_add_neg _) (qrat_add_neg _)

private theorem qc_neg_add (z : QComplex) : QComplex.add (qcNeg z) z = QComplex.zero :=
  qc_ext (qrat_neg_add _) (qrat_neg_add _)

private theorem qc_neg_neg (z : QComplex) : qcNeg (qcNeg z) = z :=
  qc_ext (qrat_neg_neg _) (qrat_neg_neg _)

private theorem qc_mul_comm (z w : QComplex) : QComplex.mul z w = QComplex.mul w z := by
  apply qc_ext
  · show QRat.sub (QRat.mul z.re w.re) (QRat.mul z.im w.im) =
      QRat.sub (QRat.mul w.re z.re) (QRat.mul w.im z.im)
    rw [qrat_mul_comm z.re w.re, qrat_mul_comm z.im w.im]
  · show QRat.add (QRat.mul z.re w.im) (QRat.mul z.im w.re) =
      QRat.add (QRat.mul w.re z.im) (QRat.mul w.im z.re)
    rw [qrat_mul_comm z.re w.im, qrat_mul_comm z.im w.re, qrat_add_comm]

private theorem qc_mul_assoc (a b c : QComplex) :
    QComplex.mul (QComplex.mul a b) c = QComplex.mul a (QComplex.mul b c) := by
  apply qc_ext
  · show QRat.add (QRat.mul (QRat.add (QRat.mul a.re b.re) (QRat.neg (QRat.mul a.im b.im))) c.re)
        (QRat.neg (QRat.mul (QRat.add (QRat.mul a.re b.im) (QRat.mul a.im b.re)) c.im)) =
      QRat.add (QRat.mul a.re (QRat.add (QRat.mul b.re c.re) (QRat.neg (QRat.mul b.im c.im))))
        (QRat.neg (QRat.mul a.im (QRat.add (QRat.mul b.re c.im) (QRat.mul b.im c.re))))
    rw [qrat_right_distrib, qrat_right_distrib, qrat_left_distrib, qrat_left_distrib,
        qrat_neg_mul, qrat_mul_neg, qrat_neg_add_distrib, qrat_neg_add_distrib,
        qrat_mul_assoc, qrat_mul_assoc, qrat_mul_assoc, qrat_mul_assoc,
        qrat_add_assoc, qrat_add_assoc]
    congr 1
    rw [← qrat_add_assoc, qrat_add_comm (QRat.neg (QRat.mul a.im (QRat.mul b.im c.re))),
        qrat_add_assoc, qrat_add_comm (QRat.neg (QRat.mul a.im (QRat.mul b.im c.re)))]
  · show QRat.add (QRat.mul (QRat.add (QRat.mul a.re b.re) (QRat.neg (QRat.mul a.im b.im))) c.im)
        (QRat.mul (QRat.add (QRat.mul a.re b.im) (QRat.mul a.im b.re)) c.re) =
      QRat.add (QRat.mul a.re (QRat.add (QRat.mul b.re c.im) (QRat.mul b.im c.re)))
        (QRat.mul a.im (QRat.add (QRat.mul b.re c.re) (QRat.neg (QRat.mul b.im c.im))))
    rw [qrat_right_distrib, qrat_right_distrib, qrat_left_distrib, qrat_left_distrib,
        qrat_neg_mul, qrat_mul_neg, qrat_mul_assoc, qrat_mul_assoc, qrat_mul_assoc,
        qrat_mul_assoc, qrat_add_assoc, qrat_add_assoc]
    congr 1
    rw [← qrat_add_assoc, qrat_add_comm (QRat.neg (QRat.mul a.im (QRat.mul b.im c.im))),
        qrat_add_assoc, qrat_add_comm (QRat.neg (QRat.mul a.im (QRat.mul b.im c.im)))]

private theorem qc_one_mul (z : QComplex) : QComplex.mul QComplex.one z = z := by
  apply qc_ext
  · show QRat.add (QRat.mul QRat.one z.re) (QRat.neg (QRat.mul QRat.zero z.im)) = z.re
    rw [qrat_one_mul, qrat_zero_mul, qrat_neg_zero, qrat_add_zero]
  · show QRat.add (QRat.mul QRat.one z.im) (QRat.mul QRat.zero z.re) = z.im
    rw [qrat_one_mul, qrat_zero_mul, qrat_add_zero]

private theorem qc_mul_one (z : QComplex) : QComplex.mul z QComplex.one = z := by
  rw [qc_mul_comm, qc_one_mul]

private theorem qc_zero_mul (z : QComplex) : QComplex.mul QComplex.zero z = QComplex.zero := by
  apply qc_ext
  · show QRat.add (QRat.mul QRat.zero z.re) (QRat.neg (QRat.mul QRat.zero z.im)) = QRat.zero
    rw [qrat_zero_mul, qrat_zero_mul, qrat_neg_zero, qrat_add_zero]
  · show QRat.add (QRat.mul QRat.zero z.im) (QRat.mul QRat.zero z.re) = QRat.zero
    rw [qrat_zero_mul, qrat_zero_mul, qrat_add_zero]

private theorem qc_mul_zero (z : QComplex) : QComplex.mul z QComplex.zero = QComplex.zero := by
  rw [qc_mul_comm, qc_zero_mul]

private theorem qc_left_distrib (a b c : QComplex) :
    QComplex.mul a (QComplex.add b c) = QComplex.add (QComplex.mul a b) (QComplex.mul a c) := by
  apply qc_ext
  · show QRat.add (QRat.mul a.re (QRat.add b.re c.re)) (QRat.neg (QRat.mul a.im (QRat.add b.im c.im))) =
      QRat.add (QRat.add (QRat.mul a.re b.re) (QRat.neg (QRat.mul a.im b.im)))
        (QRat.add (QRat.mul a.re c.re) (QRat.neg (QRat.mul a.im c.im)))
    rw [qrat_left_distrib, qrat_left_distrib, qrat_neg_add_distrib,
        qrat_add_assoc, qrat_add_assoc]
    congr 1
    rw [← qrat_add_assoc, qrat_add_comm (QRat.mul a.re c.re), qrat_add_assoc]
  · show QRat.add (QRat.mul a.re (QRat.add b.im c.im)) (QRat.mul a.im (QRat.add b.re c.re)) =
      QRat.add (QRat.add (QRat.mul a.re b.im) (QRat.mul a.im b.re))
        (QRat.add (QRat.mul a.re c.im) (QRat.mul a.im c.re))
    rw [qrat_left_distrib, qrat_left_distrib, qrat_add_assoc, qrat_add_assoc]
    congr 1
    rw [← qrat_add_assoc, qrat_add_comm (QRat.mul a.re c.im), qrat_add_assoc]

private theorem qc_right_distrib (a b c : QComplex) :
    QComplex.mul (QComplex.add a b) c = QComplex.add (QComplex.mul a c) (QComplex.mul b c) := by
  rw [qc_mul_comm, qc_left_distrib, qc_mul_comm c a, qc_mul_comm c b]

private theorem qc_neg_mul (a b : QComplex) :
    QComplex.mul (qcNeg a) b = qcNeg (QComplex.mul a b) := by
  apply qc_ext
  · show QRat.add (QRat.mul (QRat.neg a.re) b.re) (QRat.neg (QRat.mul (QRat.neg a.im) b.im)) =
      QRat.neg (QRat.add (QRat.mul a.re b.re) (QRat.neg (QRat.mul a.im b.im)))
    rw [qrat_neg_mul, qrat_neg_mul, qrat_neg_add_distrib]
  · show QRat.add (QRat.mul (QRat.neg a.re) b.im) (QRat.mul (QRat.neg a.im) b.re) =
      QRat.neg (QRat.add (QRat.mul a.re b.im) (QRat.mul a.im b.re))
    rw [qrat_neg_mul, qrat_neg_mul, qrat_neg_add_distrib]

private theorem qc_mul_neg (a b : QComplex) :
    QComplex.mul a (qcNeg b) = qcNeg (QComplex.mul a b) := by
  rw [qc_mul_comm, qc_neg_mul, qc_mul_comm]

private theorem qc_conj_conj (z : QComplex) : QComplex.conj (QComplex.conj z) = z :=
  qc_ext rfl (qrat_neg_neg _)

private theorem qc_conj_add (z w : QComplex) :
    QComplex.conj (QComplex.add z w) = QComplex.add (QComplex.conj z) (QComplex.conj w) :=
  qc_ext rfl (qrat_neg_add_distrib _ _)

private theorem qc_conj_mul (z w : QComplex) :
    QComplex.conj (QComplex.mul z w) = QComplex.mul (QComplex.conj z) (QComplex.conj w) := by
  apply qc_ext
  · show QRat.add (QRat.mul z.re w.re) (QRat.neg (QRat.mul z.im w.im)) =
      QRat.add (QRat.mul z.re w.re) (QRat.neg (QRat.mul (QRat.neg z.im) (QRat.neg w.im)))
    rw [qrat_neg_mul, qrat_mul_neg, qrat_neg_neg]
  · show QRat.neg (QRat.add (QRat.mul z.re w.im) (QRat.mul z.im w.re)) =
      QRat.add (QRat.mul z.re (QRat.neg w.im)) (QRat.mul (QRat.neg z.im) w.re)
    rw [qrat_neg_add_distrib, qrat_mul_neg, qrat_neg_mul]

private theorem qc_conj_ofRat (r : QRat) : QComplex.conj (QComplex.ofRat r) = QComplex.ofRat r :=
  qc_ext rfl qrat_neg_zero

private theorem qc_ofRat_add (r s : QRat) :
    QComplex.ofRat (QRat.add r s) = QComplex.add (QComplex.ofRat r) (QComplex.ofRat s) :=
  qc_ext rfl (qrat_zero_add QRat.zero).symm

private theorem qc_ofRat_mul (r s : QRat) :
    QComplex.ofRat (QRat.mul r s) = QComplex.mul (QComplex.ofRat r) (QComplex.ofRat s) := by
  apply qc_ext
  · show QRat.mul r s = QRat.add (QRat.mul r s) (QRat.neg (QRat.mul QRat.zero QRat.zero))
    rw [qrat_zero_mul, qrat_neg_zero, qrat_add_zero]
  · show QRat.zero = QRat.add (QRat.mul r QRat.zero) (QRat.mul QRat.zero s)
    rw [qrat_mul_zero, qrat_zero_mul, qrat_add_zero]

private theorem qc_mul_conj_self (z : QComplex) :
    QComplex.mul (QComplex.conj z) z = QComplex.ofRat (qcNormSq z) := by
  apply qc_ext
  · show QRat.add (QRat.mul z.re z.re) (QRat.neg (QRat.mul (QRat.neg z.im) z.im)) =
      QRat.add (QRat.mul z.re z.re) (QRat.mul z.im z.im)
    rw [qrat_neg_mul, qrat_neg_neg]
  · show QRat.add (QRat.mul z.re z.im) (QRat.mul (QRat.neg z.im) z.re) = QRat.zero
    rw [qrat_neg_mul, qrat_mul_comm z.im z.re, qrat_add_neg]

private theorem qc_normSq_nonneg (z : QComplex) : QRat.le QRat.zero (qcNormSq z) := by
  have h1 := qrat_sq_nonneg z.re
  have h2 := qrat_sq_nonneg z.im
  have h3 := qrat_add_le_add h1 h2
  rw [qrat_add_zero] at h3
  exact h3

private theorem qc_normSq_eq_zero {z : QComplex} (h : qcNormSq z = QRat.zero) : z = QComplex.zero := by
  have h1 := qrat_sq_nonneg z.re
  have h2 := qrat_sq_nonneg z.im
  have hr0 : QRat.mul z.re z.re = QRat.zero := by
    have hle : QRat.le (QRat.mul z.re z.re) (qcNormSq z) := by
      have ha := qrat_add_le_add_left (QRat.mul z.re z.re) h2
      rw [qrat_add_zero] at ha
      exact ha
    rw [h] at hle
    exact qrat_le_antisymm hle h1
  have hi0 : QRat.mul z.im z.im = QRat.zero := by
    have hle : QRat.le (QRat.mul z.im z.im) (qcNormSq z) := by
      have ha := qrat_add_le_add_left (QRat.mul z.im z.im) h1
      rw [qrat_add_zero, qrat_add_comm] at ha
      exact ha
    rw [h] at hle
    exact qrat_le_antisymm hle h2
  exact qc_ext (qrat_sq_eq_zero hr0) (qrat_sq_eq_zero hi0)

private theorem qc_normSq_mul (z w : QComplex) :
    qcNormSq (QComplex.mul z w) = QRat.mul (qcNormSq z) (qcNormSq w) := by
  have h : QComplex.ofRat (qcNormSq (QComplex.mul z w)) =
      QComplex.ofRat (QRat.mul (qcNormSq z) (qcNormSq w)) := by
    rw [← qc_mul_conj_self, qc_conj_mul, qc_ofRat_mul, ← qc_mul_conj_self z, ← qc_mul_conj_self w]
    rw [qc_mul_assoc, ← qc_mul_assoc (QComplex.conj w), qc_mul_comm (QComplex.conj w) z,
        qc_mul_assoc z, ← qc_mul_assoc]
  exact congrArg QComplex.re h

private theorem qc_normSq_conj (z : QComplex) : qcNormSq (QComplex.conj z) = qcNormSq z := by
  unfold qcNormSq QComplex.conj
  dsimp
  rw [qrat_neg_mul, qrat_mul_neg, qrat_neg_neg]

private theorem qc_normSq_neg (z : QComplex) : qcNormSq (qcNeg z) = qcNormSq z := by
  unfold qcNormSq qcNeg
  dsimp
  rw [qrat_neg_mul, qrat_mul_neg, qrat_neg_neg, qrat_neg_mul, qrat_mul_neg, qrat_neg_neg]

private def qcInv (z : QComplex) : QComplex :=
  QComplex.mul (QComplex.ofRat (qratInv (qcNormSq z))) (QComplex.conj z)

private theorem qc_mul_inv {z : QComplex} (hz : z ≠ QComplex.zero) :
    QComplex.mul z (qcInv z) = QComplex.one := by
  have hn : qcNormSq z ≠ QRat.zero := fun h => hz (qc_normSq_eq_zero h)
  unfold qcInv
  rw [qc_mul_comm z, qc_mul_assoc, qc_mul_conj_self, ← qc_ofRat_mul, qrat_inv_mul hn]
  rfl

private theorem qc_inv_mul {z : QComplex} (hz : z ≠ QComplex.zero) :
    QComplex.mul (qcInv z) z = QComplex.one := by
  rw [qc_mul_comm, qc_mul_inv hz]

/-! ## Section 2: General Algebra of CStarAlg, PreHilbert, HilbertMod, State, and Cauchy-Schwarz -/

private theorem cs_add_zero (A : CStarAlg) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem cs_neg_add (A : CStarAlg) (a : A.Carrier) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private theorem cs_add_cancel_left (A : CStarAlg) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, cs_neg_add, A.zero_add, A.zero_add] at h1
  exact h1

private theorem cs_zero_smul (A : CStarAlg) (a : A.Carrier) :
    A.smul QComplex.zero a = A.zero := by
  apply cs_add_cancel_left A (a := A.smul QComplex.zero a)
  rw [← A.add_smul, qc_zero_add, cs_add_zero]

private theorem cs_neg_eq_smul (A : CStarAlg) (a : A.Carrier) :
    A.neg a = A.smul (qcNeg QComplex.one) a := by
  apply cs_add_cancel_left A (a := a)
  have h1 : A.add a (A.smul (qcNeg QComplex.one) a) =
      A.add (A.smul QComplex.one a) (A.smul (qcNeg QComplex.one) a) := by
    rw [A.smul_one]
  rw [A.add_neg, h1, ← A.add_smul, qc_add_neg, cs_zero_smul]

private theorem cs_smul_zero (A : CStarAlg) (c : QComplex) : A.smul c A.zero = A.zero := by
  apply cs_add_cancel_left A (a := A.smul c A.zero)
  rw [← A.smul_add, A.zero_add, cs_add_zero]

private theorem cs_zero_mul (A : CStarAlg) (a : A.Carrier) : A.mul A.zero a = A.zero := by
  apply cs_add_cancel_left A (a := A.mul A.zero a)
  rw [← A.right_distrib, A.zero_add, cs_add_zero]

private theorem cs_mul_zero (A : CStarAlg) (a : A.Carrier) : A.mul a A.zero = A.zero := by
  apply cs_add_cancel_left A (a := A.mul a A.zero)
  rw [← A.left_distrib, A.zero_add, cs_add_zero]

private theorem cs_neg_mul (A : CStarAlg) (a b : A.Carrier) :
    A.mul (A.neg a) b = A.neg (A.mul a b) := by
  rw [cs_neg_eq_smul, A.smul_mul_left, ← cs_neg_eq_smul]

private theorem cs_mul_neg (A : CStarAlg) (a b : A.Carrier) :
    A.mul a (A.neg b) = A.neg (A.mul a b) := by
  rw [cs_neg_eq_smul, A.smul_mul_right, ← cs_neg_eq_smul]

private theorem cs_star_zero (A : CStarAlg) : A.star A.zero = A.zero := by
  apply cs_add_cancel_left A (a := A.star A.zero)
  rw [← A.star_add, A.zero_add, cs_add_zero]

private theorem cs_star_neg (A : CStarAlg) (a : A.Carrier) :
    A.star (A.neg a) = A.neg (A.star a) := by
  apply cs_add_cancel_left A (a := A.star a)
  rw [← A.star_add, A.add_neg, cs_star_zero, A.add_neg]

private theorem ph_add_zero (H : PreHilbert) (x : H.Carrier) : H.add x H.zero = x := by
  rw [H.add_comm, H.zero_add]

private theorem ph_neg_add (H : PreHilbert) (x : H.Carrier) : H.add (H.neg x) x = H.zero := by
  rw [H.add_comm, H.add_neg]

private theorem ph_add_cancel_left (H : PreHilbert) {x y z : H.Carrier}
    (h : H.add x y = H.add x z) : y = z := by
  have h1 := congrArg (H.add (H.neg x)) h
  rw [← H.add_assoc, ← H.add_assoc, ph_neg_add, H.zero_add, H.zero_add] at h1
  exact h1

private theorem ph_zero_smul (H : PreHilbert) (x : H.Carrier) :
    H.smul QComplex.zero x = H.zero := by
  apply ph_add_cancel_left H (x := H.smul QComplex.zero x)
  rw [← H.add_smul, qc_zero_add, ph_add_zero]

private theorem ph_smul_zero (H : PreHilbert) (c : QComplex) : H.smul c H.zero = H.zero := by
  apply ph_add_cancel_left H (x := H.smul c H.zero)
  rw [← H.smul_add, H.zero_add, ph_add_zero]

private theorem ph_neg_eq_smul (H : PreHilbert) (x : H.Carrier) :
    H.neg x = H.smul (qcNeg QComplex.one) x := by
  apply ph_add_cancel_left H (x := x)
  have h1 : H.add x (H.smul (qcNeg QComplex.one) x) =
      H.add (H.smul QComplex.one x) (H.smul (qcNeg QComplex.one) x) := by
    rw [H.smul_one]
  rw [H.add_neg, h1, ← H.add_smul, qc_add_neg, ph_zero_smul]

private theorem ph_neg_zero (H : PreHilbert) : H.neg H.zero = H.zero := by
  apply ph_add_cancel_left H (x := H.zero)
  rw [H.add_neg, H.zero_add]

private theorem ph_inner_zero_right (H : PreHilbert) (x : H.Carrier) :
    H.inner x H.zero = QComplex.zero := by
  rw [← ph_zero_smul H H.zero, H.inner_smul_right, qc_zero_mul]

private theorem ph_inner_zero_left (H : PreHilbert) (x : H.Carrier) :
    H.inner H.zero x = QComplex.zero := by
  rw [← H.inner_conj, ph_inner_zero_right]; exact qc_ext rfl qrat_neg_zero

private theorem ph_inner_add_left (H : PreHilbert) (x y z : H.Carrier) :
    H.inner (H.add x y) z = QComplex.add (H.inner x z) (H.inner y z) := by
  rw [← H.inner_conj, H.inner_add_right, qc_conj_add, H.inner_conj, H.inner_conj]

private theorem ph_inner_smul_left (H : PreHilbert) (c : QComplex) (x y : H.Carrier) :
    H.inner (H.smul c x) y = QComplex.mul (QComplex.conj c) (H.inner x y) := by
  rw [← H.inner_conj, H.inner_smul_right, qc_conj_mul, H.inner_conj]

private theorem ph_inner_neg_right (H : PreHilbert) (x y : H.Carrier) :
    H.inner x (H.neg y) = qcNeg (H.inner x y) := by
  rw [ph_neg_eq_smul, H.inner_smul_right, qc_neg_mul, qc_one_mul]

private theorem ph_inner_neg_left (H : PreHilbert) (x y : H.Carrier) :
    H.inner (H.neg x) y = qcNeg (H.inner x y) := by
  rw [ph_neg_eq_smul, ph_inner_smul_left]
  have hc : QComplex.conj (qcNeg QComplex.one) = qcNeg QComplex.one := by
    apply qc_ext
    · rfl
    · show QRat.neg (QRat.neg QRat.zero) = QRat.neg QRat.zero
      rw [qrat_neg_zero, qrat_neg_zero]
  rw [hc, qc_neg_mul, qc_one_mul]

private theorem hm_add_zero {B : CStarAlg} (E : HilbertMod B) (x : E.Carrier) :
    E.add x E.zero = x := by
  rw [E.add_comm, E.zero_add]

private theorem hm_neg_add {B : CStarAlg} (E : HilbertMod B) (x : E.Carrier) :
    E.add (E.neg x) x = E.zero := by
  rw [E.add_comm, E.add_neg]

private theorem hm_add_cancel_left {B : CStarAlg} (E : HilbertMod B) {x y z : E.Carrier}
    (h : E.add x y = E.add x z) : y = z := by
  have h1 := congrArg (E.add (E.neg x)) h
  rw [← E.add_assoc, ← E.add_assoc, hm_neg_add, E.zero_add, E.zero_add] at h1
  exact h1

private theorem hm_zero_smulC {B : CStarAlg} (E : HilbertMod B) (x : E.Carrier) :
    E.smulC QComplex.zero x = E.zero := by
  apply hm_add_cancel_left E (x := E.smulC QComplex.zero x)
  rw [← E.add_smulC, qc_zero_add, hm_add_zero]

private theorem hm_smulC_zero {B : CStarAlg} (E : HilbertMod B) (c : QComplex) :
    E.smulC c E.zero = E.zero := by
  apply hm_add_cancel_left E (x := E.smulC c E.zero)
  rw [← E.smulC_add, E.zero_add, hm_add_zero]

private theorem hm_neg_eq_smulC {B : CStarAlg} (E : HilbertMod B) (x : E.Carrier) :
    E.neg x = E.smulC (qcNeg QComplex.one) x := by
  apply hm_add_cancel_left E (x := x)
  have h1 : E.add x (E.smulC (qcNeg QComplex.one) x) =
      E.add (E.smulC QComplex.one x) (E.smulC (qcNeg QComplex.one) x) := by
    rw [E.smulC_one]
  rw [E.add_neg, h1, ← E.add_smulC, qc_add_neg, hm_zero_smulC]

private theorem hm_neg_add_distrib {B : CStarAlg} (E : HilbertMod B) (x y : E.Carrier) :
    E.neg (E.add x y) = E.add (E.neg x) (E.neg y) := by
  rw [hm_neg_eq_smulC, E.smulC_add, ← hm_neg_eq_smulC, ← hm_neg_eq_smulC]

private theorem hm_smulB_zero_right {B : CStarAlg} (E : HilbertMod B) (x : E.Carrier) :
    E.smulB x B.zero = E.zero := by
  apply hm_add_cancel_left E (x := E.smulB x B.zero)
  rw [← E.smulB_add_right, B.zero_add, hm_add_zero]

private theorem hm_smulB_neg_right {B : CStarAlg} (E : HilbertMod B) (x : E.Carrier) (b : B.Carrier) :
    E.smulB x (B.neg b) = E.neg (E.smulB x b) := by
  rw [cs_neg_eq_smul, E.smulB_smulC_right, ← hm_neg_eq_smulC]

private theorem hm_inner_add_left {B : CStarAlg} (E : HilbertMod B) (x y z : E.Carrier) :
    E.inner (E.add x y) z = B.add (E.inner x z) (E.inner y z) := by
  rw [← E.inner_star, E.inner_add_right, B.star_add, E.inner_star, E.inner_star]

private theorem hm_inner_smulC_left {B : CStarAlg} (E : HilbertMod B) (c : QComplex) (x y : E.Carrier) :
    E.inner (E.smulC c x) y = B.smul (QComplex.conj c) (E.inner x y) := by
  rw [← E.inner_star, E.inner_smulC_right, B.star_smul, E.inner_star]

private theorem hm_inner_smulB_left {B : CStarAlg} (E : HilbertMod B) (x y : E.Carrier) (b : B.Carrier) :
    E.inner (E.smulB x b) y = B.mul (B.star b) (E.inner x y) := by
  rw [← E.inner_star, E.inner_smulB_right, B.star_mul, E.inner_star]

private theorem hm_inner_neg_right {B : CStarAlg} (E : HilbertMod B) (x y : E.Carrier) :
    E.inner x (E.neg y) = B.neg (E.inner x y) := by
  rw [hm_neg_eq_smulC, E.inner_smulC_right, ← cs_neg_eq_smul]

private theorem hm_inner_neg_left {B : CStarAlg} (E : HilbertMod B) (x y : E.Carrier) :
    E.inner (E.neg x) y = B.neg (E.inner x y) := by
  rw [← E.inner_star, hm_inner_neg_right, cs_star_neg, E.inner_star]

private theorem hm_inner_zero_right {B : CStarAlg} (E : HilbertMod B) (x : E.Carrier) :
    E.inner x E.zero = B.zero := by
  rw [← hm_zero_smulC E E.zero, E.inner_smulC_right, cs_zero_smul]

private theorem state_map_zero {B : CStarAlg} (τ : State B) : τ.eval B.zero = QComplex.zero := by
  rw [← cs_zero_smul B B.zero, τ.map_smul, qc_zero_mul]

private theorem state_map_neg {B : CStarAlg} (τ : State B) (a : B.Carrier) :
    τ.eval (B.neg a) = qcNeg (τ.eval a) := by
  rw [cs_neg_eq_smul, τ.map_smul, qc_neg_mul, qc_one_mul]

private theorem state_le_of_pos_sub {B : CStarAlg} (τ : State B) {a b : B.Carrier}
    (h : B.IsPos (B.add b (B.neg a))) :
    QRat.le (τ.eval a).re (τ.eval b).re := by
  have hp := τ.pos_re _ h
  rw [τ.map_add, state_map_neg] at hp
  exact qrat_le_of_sub_nonneg hp

/-- General Cauchy-Schwarz for any positive-semidefinite Hermitian form on a module. -/
private theorem semidef_cauchy_schwarz {α : Type}
    (add : α → α → α) (smul : QComplex → α → α) (ip : α → α → QComplex)
    (ip_add_r : ∀ x y z, ip x (add y z) = QComplex.add (ip x y) (ip x z))
    (ip_smul_r : ∀ c x y, ip x (smul c y) = QComplex.mul c (ip x y))
    (ip_conj : ∀ x y, QComplex.conj (ip x y) = ip y x)
    (ip_im : ∀ x, (ip x x).im = QRat.zero)
    (ip_nonneg : ∀ x, QRat.le QRat.zero (ip x x).re)
    (x y : α) :
    QRat.le (qcNormSq (ip x y)) (QRat.mul (ip x x).re (ip y y).re) := by
  have ip_add_l : ∀ u v w, ip (add u v) w = QComplex.add (ip u w) (ip v w) := fun u v w => by
    rw [← ip_conj, ip_add_r, qc_conj_add, ip_conj, ip_conj]
  have ip_smul_l : ∀ c u v, ip (smul c u) v = QComplex.mul (QComplex.conj c) (ip u v) := fun c u v => by
    rw [← ip_conj, ip_smul_r, qc_conj_mul, ip_conj]
  have hexpand : ∀ a b : QComplex,
      QRat.le QRat.zero
        (QRat.add (QRat.mul (qcNormSq a) (ip x x).re)
          (QRat.add (QRat.mul (qcNormSq b) (ip y y).re)
            (QRat.add (QComplex.mul (QComplex.conj a) (QComplex.mul b (ip x y))).re
              (QComplex.mul (QComplex.conj b) (QComplex.mul a (ip y x))).re))) := by
    intro a b
    have hnn := ip_nonneg (add (smul a x) (smul b y))
    rw [ip_add_l, ip_add_r, ip_add_r, ip_smul_l, ip_smul_l, ip_smul_l, ip_smul_l,
        ip_smul_r, ip_smul_r, ip_smul_r, ip_smul_r] at hnn
    have h1 : QComplex.mul (QComplex.conj a) (QComplex.mul a (ip x x)) =
        QComplex.ofRat (QRat.mul (qcNormSq a) (ip x x).re) := by
      rw [← qc_mul_assoc, qc_mul_conj_self]
      have hx : ip x x = QComplex.ofRat (ip x x).re := qc_ext rfl (ip_im x)
      exact (congrArg (QComplex.mul (QComplex.ofRat (qcNormSq a))) hx).trans (qc_ofRat_mul _ _).symm
    have h2 : QComplex.mul (QComplex.conj b) (QComplex.mul b (ip y y)) =
        QComplex.ofRat (QRat.mul (qcNormSq b) (ip y y).re) := by
      rw [← qc_mul_assoc, qc_mul_conj_self]
      have hy : ip y y = QComplex.ofRat (ip y y).re := qc_ext rfl (ip_im y)
      exact (congrArg (QComplex.mul (QComplex.ofRat (qcNormSq b))) hy).trans (qc_ofRat_mul _ _).symm
    rw [h1, h2] at hnn
    change QRat.le QRat.zero
      (QRat.add (QRat.add (QRat.mul (qcNormSq a) (ip x x).re)
          (QComplex.mul (QComplex.conj a) (QComplex.mul b (ip x y))).re)
        (QRat.add (QComplex.mul (QComplex.conj b) (QComplex.mul a (ip y x))).re
          (QRat.mul (qcNormSq b) (ip y y).re))) at hnn
    have hrearr :
        QRat.add (QRat.add (QRat.mul (qcNormSq a) (ip x x).re)
            (QComplex.mul (QComplex.conj a) (QComplex.mul b (ip x y))).re)
          (QRat.add (QComplex.mul (QComplex.conj b) (QComplex.mul a (ip y x))).re
            (QRat.mul (qcNormSq b) (ip y y).re)) =
        QRat.add (QRat.mul (qcNormSq a) (ip x x).re)
          (QRat.add (QRat.mul (qcNormSq b) (ip y y).re)
            (QRat.add (QComplex.mul (QComplex.conj a) (QComplex.mul b (ip x y))).re
              (QComplex.mul (QComplex.conj b) (QComplex.mul a (ip y x))).re)) := by
      rw [qrat_add_assoc]
      congr 1
      rw [qrat_add_comm (QComplex.mul (QComplex.conj b) _).re (QRat.mul (qcNormSq b) (ip y y).re),
          ← qrat_add_assoc, qrat_add_comm (QComplex.mul (QComplex.conj a) _).re (QRat.mul (qcNormSq b) (ip y y).re),
          qrat_add_assoc]
    rw [hrearr] at hnn
    exact hnn
  by_cases hy0 : (ip y y).re = QRat.zero
  · rw [hy0, qrat_mul_zero]
    by_cases hxy : ip x y = QComplex.zero
    · rw [hxy]
      change QRat.le (QRat.add (QRat.mul QRat.zero QRat.zero) (QRat.mul QRat.zero QRat.zero)) QRat.zero
      rw [qrat_zero_mul, qrat_add_zero]
      exact qrat_le_refl _
    · exfalso
      let t : QRat := QRat.add (ip x x).re QRat.one
      let a : QComplex := QComplex.one
      let b : QComplex := qcNeg (QComplex.mul (QComplex.ofRat t) (qcInv (ip x y)))
      have h := hexpand a b
      rw [hy0, qrat_mul_zero, qrat_zero_add] at h
      have hna : qcNormSq a = QRat.one := by
        change QRat.add (QRat.mul QRat.one QRat.one) (QRat.mul QRat.zero QRat.zero) = QRat.one
        rw [qrat_one_mul, qrat_zero_mul, qrat_add_zero]
      rw [hna, qrat_one_mul] at h
      have hconj1 : QComplex.conj a = QComplex.one := qc_conj_ofRat QRat.one
      have hterm1 : QComplex.mul (QComplex.conj a) (QComplex.mul b (ip x y)) =
          QComplex.ofRat (QRat.neg t) := by
        rw [hconj1, qc_one_mul]
        change QComplex.mul (qcNeg (QComplex.mul (QComplex.ofRat t) (qcInv (ip x y)))) (ip x y) = _
        rw [qc_neg_mul, qc_mul_assoc, qc_inv_mul hxy, qc_mul_one]
        exact qc_ext rfl qrat_neg_zero.symm
      have hterm2 : QComplex.mul (QComplex.conj b) (QComplex.mul a (ip y x)) =
          QComplex.ofRat (QRat.neg t) := by
        have hconj_eq : QComplex.mul (QComplex.conj b) (QComplex.mul a (ip y x)) =
            QComplex.conj (QComplex.mul (QComplex.conj a) (QComplex.mul b (ip x y))) := by
          rw [qc_conj_mul, qc_conj_mul, qc_conj_conj, ip_conj,
              ← qc_mul_assoc, ← qc_mul_assoc, qc_mul_comm (QComplex.conj b) a]
        rw [hconj_eq, hterm1, qc_conj_ofRat]
      rw [hterm1, hterm2] at h
      change QRat.le QRat.zero (QRat.add (ip x x).re (QRat.add (QRat.neg t) (QRat.neg t))) at h
      have hcalc : QRat.add (ip x x).re (QRat.add (QRat.neg t) (QRat.neg t)) =
          QRat.neg (QRat.add (ip x x).re (QRat.add QRat.one QRat.one)) := by
        unfold t
        rw [qrat_neg_add_distrib, ← qrat_add_assoc (ip x x).re, ← qrat_add_assoc (ip x x).re,
            qrat_add_neg, qrat_zero_add, qrat_add_comm (QRat.neg QRat.one),
            qrat_add_assoc, qrat_neg_add_distrib, qrat_neg_add_distrib]
      rw [hcalc] at h
      have hpos : QRat.lt QRat.zero (QRat.add (ip x x).re (QRat.add QRat.one QRat.one)) := by
        have h2 : QRat.lt QRat.zero (QRat.add QRat.one QRat.one) :=
          qrat_add_pos_of_pos_of_nonneg qrat_zero_lt_one qrat_zero_lt_one.1
        rw [qrat_add_comm]
        exact qrat_add_pos_of_pos_of_nonneg h2 (ip_nonneg x)
      have hle0 : QRat.le (QRat.add (ip x x).re (QRat.add QRat.one QRat.one)) QRat.zero := by
        have h2 := qrat_add_le_add_left (QRat.add (ip x x).re (QRat.add QRat.one QRat.one)) h
        rw [qrat_add_zero, qrat_add_neg] at h2
        exact h2
      exact hpos.2 (qrat_le_antisymm hpos.1 hle0)
  · have hy_pos : QRat.lt QRat.zero (ip y y).re := ⟨ip_nonneg y, fun h => hy0 h.symm⟩
    let a : QComplex := QComplex.ofRat (ip y y).re
    let b : QComplex := qcNeg (QComplex.conj (ip x y))
    have h := hexpand a b
    have hna : qcNormSq a = QRat.mul (ip y y).re (ip y y).re := by
      change QRat.add (QRat.mul (ip y y).re (ip y y).re) (QRat.mul QRat.zero QRat.zero) = _
      rw [qrat_zero_mul, qrat_add_zero]
    have hnb : qcNormSq b = qcNormSq (ip x y) := by
      unfold b
      rw [qc_normSq_neg, qc_normSq_conj]
    have hterm1 : QComplex.mul (QComplex.conj a) (QComplex.mul b (ip x y)) =
        QComplex.ofRat (QRat.neg (QRat.mul (ip y y).re (qcNormSq (ip x y)))) := by
      unfold a b
      rw [qc_conj_ofRat, qc_neg_mul, qc_mul_conj_self, qc_mul_neg, ← qc_ofRat_mul]
      exact qc_ext rfl qrat_neg_zero.symm
    have hterm2 : QComplex.mul (QComplex.conj b) (QComplex.mul a (ip y x)) =
        QComplex.ofRat (QRat.neg (QRat.mul (ip y y).re (qcNormSq (ip x y)))) := by
      have hconj_eq : QComplex.mul (QComplex.conj b) (QComplex.mul a (ip y x)) =
          QComplex.conj (QComplex.mul (QComplex.conj a) (QComplex.mul b (ip x y))) := by
        rw [qc_conj_mul, qc_conj_mul, qc_conj_conj, ip_conj,
            ← qc_mul_assoc, ← qc_mul_assoc, qc_mul_comm (QComplex.conj b) a]
      rw [hconj_eq, hterm1, qc_conj_ofRat]
    rw [hna, hnb, hterm1, hterm2] at h
    change QRat.le QRat.zero
      (QRat.add (QRat.mul (QRat.mul (ip y y).re (ip y y).re) (ip x x).re)
        (QRat.add (QRat.mul (qcNormSq (ip x y)) (ip y y).re)
          (QRat.add (QRat.neg (QRat.mul (ip y y).re (qcNormSq (ip x y))))
            (QRat.neg (QRat.mul (ip y y).re (qcNormSq (ip x y))))))) at h
    have hsimp :
        QRat.add (QRat.mul (qcNormSq (ip x y)) (ip y y).re)
          (QRat.add (QRat.neg (QRat.mul (ip y y).re (qcNormSq (ip x y))))
            (QRat.neg (QRat.mul (ip y y).re (qcNormSq (ip x y))))) =
        QRat.neg (QRat.mul (ip y y).re (qcNormSq (ip x y))) := by
      rw [qrat_mul_comm (qcNormSq (ip x y)) (ip y y).re, ← qrat_add_assoc,
          qrat_add_neg, qrat_zero_add]
    rw [hsimp, qrat_mul_assoc (ip y y).re (ip y y).re,
        qrat_mul_comm (ip y y).re (ip x x).re, ← qrat_mul_neg, ← qrat_left_distrib] at h
    have hmul := qrat_mul_le_mul_of_nonneg_left (qrat_inv_pos hy_pos).1 h
    rw [qrat_mul_zero, ← qrat_mul_assoc, qrat_inv_mul hy0, qrat_one_mul] at hmul
    exact qrat_le_of_sub_nonneg hmul

/-! ## Section 3: GNS Constructions H_τ(E) and L²(B, τ) -/

private theorem state_inner_im {B : CStarAlg} (E : HilbertMod B) (τ : State B) (x : E.Carrier) :
    (τ.eval (E.inner x x)).im = QRat.zero :=
  τ.pos_im _ (E.inner_pos x)

private theorem state_inner_nonneg {B : CStarAlg} (E : HilbertMod B) (τ : State B) (x : E.Carrier) :
    QRat.le QRat.zero (τ.eval (E.inner x x)).re :=
  τ.pos_re _ (E.inner_pos x)

private theorem state_cs {B : CStarAlg} (E : HilbertMod B) (τ : State B) (x y : E.Carrier) :
    QRat.le (qcNormSq (τ.eval (E.inner x y)))
      (QRat.mul (τ.eval (E.inner x x)).re (τ.eval (E.inner y y)).re) :=
  semidef_cauchy_schwarz E.add E.smulC (fun u v => τ.eval (E.inner u v))
    (fun u v w => by rw [E.inner_add_right, τ.map_add])
    (fun c u v => by rw [E.inner_smulC_right, τ.map_smul])
    (fun u v => by rw [← τ.map_star, E.inner_star])
    (state_inner_im E τ) (state_inner_nonneg E τ) x y

private theorem state_null_inner_right {B : CStarAlg} (E : HilbertMod B) (τ : State B)
    {y : E.Carrier} (hy : (τ.eval (E.inner y y)).re = QRat.zero) (x : E.Carrier) :
    τ.eval (E.inner x y) = QComplex.zero := by
  have h := state_cs E τ x y
  rw [hy, qrat_mul_zero] at h
  exact qc_normSq_eq_zero (qrat_le_antisymm h (qc_normSq_nonneg _))

private theorem state_null_inner_left {B : CStarAlg} (E : HilbertMod B) (τ : State B)
    {x : E.Carrier} (hx : (τ.eval (E.inner x x)).re = QRat.zero) (y : E.Carrier) :
    τ.eval (E.inner x y) = QComplex.zero := by
  have h := state_null_inner_right E τ hx y
  rw [← E.inner_star, τ.map_star, h]
  exact qc_ext rfl qrat_neg_zero

private theorem state_null_add {B : CStarAlg} (E : HilbertMod B) (τ : State B)
    {x y : E.Carrier} (hx : (τ.eval (E.inner x x)).re = QRat.zero)
    (hy : (τ.eval (E.inner y y)).re = QRat.zero) :
    (τ.eval (E.inner (E.add x y) (E.add x y))).re = QRat.zero := by
  rw [hm_inner_add_left, E.inner_add_right, E.inner_add_right, τ.map_add, τ.map_add, τ.map_add,
      state_null_inner_right E τ hy x, state_null_inner_left E τ hy x]
  change QRat.add (QRat.add (τ.eval (E.inner x x)).re QRat.zero)
    (QRat.add QRat.zero (τ.eval (E.inner y y)).re) = QRat.zero
  rw [hx, hy, qrat_add_zero, qrat_zero_add]

private theorem state_null_smulC {B : CStarAlg} (E : HilbertMod B) (τ : State B)
    (c : QComplex) {x : E.Carrier} (hx : (τ.eval (E.inner x x)).re = QRat.zero) :
    (τ.eval (E.inner (E.smulC c x) (E.smulC c x))).re = QRat.zero := by
  rw [hm_inner_smulC_left, E.inner_smulC_right, τ.map_smul, τ.map_smul,
      ← qc_mul_assoc, qc_mul_conj_self]
  have h0 : τ.eval (E.inner x x) = QComplex.zero := qc_ext hx (state_inner_im E τ x)
  rw [h0, qc_mul_zero]; rfl

private theorem state_null_neg {B : CStarAlg} (E : HilbertMod B) (τ : State B)
    {x : E.Carrier} (hx : (τ.eval (E.inner x x)).re = QRat.zero) :
    (τ.eval (E.inner (E.neg x) (E.neg x))).re = QRat.zero := by
  rw [hm_neg_eq_smulC]; exact state_null_smulC E τ _ hx

private def gnsModRel {B : CStarAlg} (E : HilbertMod B) (τ : State B) (x y : E.Carrier) : Prop :=
  (τ.eval (E.inner (E.add x (E.neg y)) (E.add x (E.neg y)))).re = QRat.zero

private def gnsModSetoid {B : CStarAlg} (E : HilbertMod B) (τ : State B) : Setoid E.Carrier where
  r := gnsModRel E τ
  iseqv :=
    { refl := fun x => by
        unfold gnsModRel
        rw [E.add_neg, hm_inner_zero_right, state_map_zero]; rfl
      symm := fun {x y} h => by
        unfold gnsModRel at *
        have hneg : E.add y (E.neg x) = E.neg (E.add x (E.neg y)) := by
          rw [hm_neg_add_distrib, E.add_comm]
          congr 1
          apply hm_add_cancel_left E (x := E.neg y)
          rw [E.add_neg, hm_neg_add]
        rw [hneg]
        exact state_null_neg E τ h
      trans := fun {x y z} h1 h2 => by
        unfold gnsModRel at *
        have hsum : E.add x (E.neg z) = E.add (E.add x (E.neg y)) (E.add y (E.neg z)) := by
          rw [E.add_assoc, ← E.add_assoc (E.neg y), hm_neg_add, E.zero_add]
        rw [hsum]
        exact state_null_add E τ h1 h2 }

private abbrev GnsQuot {B : CStarAlg} (E : HilbertMod B) (τ : State B) : Type :=
  Quotient (gnsModSetoid E τ)

private def gnsMod {B : CStarAlg} (E : HilbertMod B) (τ : State B) : PreHilbert where
  Carrier := GnsQuot E τ
  zero := Quotient.mk (gnsModSetoid E τ) E.zero
  add := fun x y => Quotient.liftOn₂ x y
    (fun a b => Quotient.mk (gnsModSetoid E τ) (E.add a b))
    fun x1 y1 x2 y2 hx hy => by
      apply Quotient.sound
      change (τ.eval (E.inner (E.add (E.add x1 y1) (E.neg (E.add x2 y2)))
        (E.add (E.add x1 y1) (E.neg (E.add x2 y2))))).re = QRat.zero
      have hre : E.add (E.add x1 y1) (E.neg (E.add x2 y2)) =
          E.add (E.add x1 (E.neg x2)) (E.add y1 (E.neg y2)) := by
        rw [hm_neg_add_distrib, E.add_assoc, ← E.add_assoc y1, E.add_comm y1 (E.neg x2),
            E.add_assoc (E.neg x2), ← E.add_assoc]
      rw [hre]
      exact state_null_add E τ hx hy
  neg := fun x => Quotient.liftOn x
    (fun a => Quotient.mk (gnsModSetoid E τ) (E.neg a))
    fun x1 x2 hx => by
      apply Quotient.sound
      change (τ.eval (E.inner (E.add (E.neg x1) (E.neg (E.neg x2)))
        (E.add (E.neg x1) (E.neg (E.neg x2))))).re = QRat.zero
      have hre : E.add (E.neg x1) (E.neg (E.neg x2)) = E.neg (E.add x1 (E.neg x2)) := by
        rw [hm_neg_add_distrib]
      rw [hre]
      exact state_null_neg E τ hx
  smul := fun c x => Quotient.liftOn x
    (fun a => Quotient.mk (gnsModSetoid E τ) (E.smulC c a))
    fun x1 x2 hx => by
      apply Quotient.sound
      change (τ.eval (E.inner (E.add (E.smulC c x1) (E.neg (E.smulC c x2)))
        (E.add (E.smulC c x1) (E.neg (E.smulC c x2))))).re = QRat.zero
      have hre : E.add (E.smulC c x1) (E.neg (E.smulC c x2)) = E.smulC c (E.add x1 (E.neg x2)) := by
        rw [E.smulC_add, hm_neg_eq_smulC, hm_neg_eq_smulC, ← E.smulC_mul_assoc, ← E.smulC_mul_assoc,
            qc_mul_comm]
      rw [hre]
      exact state_null_smulC E τ c hx
  grading := fun x => Quotient.liftOn x
    (fun a => Quotient.mk (gnsModSetoid E τ) (E.grading a))
    fun x1 x2 hx => by
      apply Quotient.sound
      change (τ.eval (E.inner (E.add (E.grading x1) (E.neg (E.grading x2)))
        (E.add (E.grading x1) (E.neg (E.grading x2))))).re = QRat.zero
      have hng : E.neg (E.grading x2) = E.grading (E.neg x2) := by
        rw [hm_neg_eq_smulC, hm_neg_eq_smulC, E.grading_smulC]
      rw [hng, ← E.grading_add, E.grading_unitary]
      exact hx
  inner := fun x y => Quotient.liftOn₂ x y
    (fun a b => τ.eval (E.inner a b))
    fun x1 y1 x2 y2 hx hy => by
      have h1 : τ.eval (E.inner x1 y1) = τ.eval (E.inner x2 y1) := by
        have hdecomp : x1 = E.add (E.add x1 (E.neg x2)) x2 := by
          rw [E.add_assoc, hm_neg_add, hm_add_zero]
        have heq : τ.eval (E.inner x1 y1) = τ.eval (E.inner (E.add (E.add x1 (E.neg x2)) x2) y1) := by
          rw [← hdecomp]
        rw [heq, hm_inner_add_left, τ.map_add, state_null_inner_left E τ hx y1, qc_zero_add]
      have h2 : τ.eval (E.inner x2 y1) = τ.eval (E.inner x2 y2) := by
        have hdecomp : y1 = E.add (E.add y1 (E.neg y2)) y2 := by
          rw [E.add_assoc, hm_neg_add, hm_add_zero]
        have heq : τ.eval (E.inner x2 y1) = τ.eval (E.inner x2 (E.add (E.add y1 (E.neg y2)) y2)) := by
          rw [← hdecomp]
        rw [heq, E.inner_add_right, τ.map_add, state_null_inner_right E τ hy x2, qc_zero_add]
      exact h1.trans h2
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
    congrArg (Quotient.mk (gnsModSetoid E τ)) (E.add_assoc a b c)
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b =>
    congrArg (Quotient.mk (gnsModSetoid E τ)) (E.add_comm a b)
  zero_add := fun x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (gnsModSetoid E τ)) (E.zero_add a)
  add_neg := fun x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (gnsModSetoid E τ)) (E.add_neg a)
  smul_one := fun x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (gnsModSetoid E τ)) (E.smulC_one a)
  smul_add := fun c x y => Quotient.inductionOn₂ x y fun a b =>
    congrArg (Quotient.mk (gnsModSetoid E τ)) (E.smulC_add c a b)
  add_smul := fun c d x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (gnsModSetoid E τ)) (E.add_smulC c d a)
  smul_mul_assoc := fun c d x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (gnsModSetoid E τ)) (E.smulC_mul_assoc c d a)
  grading_add := fun x y => Quotient.inductionOn₂ x y fun a b =>
    congrArg (Quotient.mk (gnsModSetoid E τ)) (E.grading_add a b)
  grading_smul := fun c x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (gnsModSetoid E τ)) (E.grading_smulC c a)
  grading_invol := fun x => Quotient.inductionOn x fun a =>
    congrArg (Quotient.mk (gnsModSetoid E τ)) (E.grading_invol a)
  grading_unitary := fun x y => Quotient.inductionOn₂ x y fun a b => by
    show τ.eval (E.inner (E.grading a) (E.grading b)) = τ.eval (E.inner a b)
    rw [E.grading_unitary]
  inner_add_right := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    show τ.eval (E.inner a (E.add b c)) = QComplex.add (τ.eval (E.inner a b)) (τ.eval (E.inner a c))
    rw [E.inner_add_right, τ.map_add]
  inner_smul_right := fun c x y => Quotient.inductionOn₂ x y fun a b => by
    show τ.eval (E.inner a (E.smulC c b)) = QComplex.mul c (τ.eval (E.inner a b))
    rw [E.inner_smulC_right, τ.map_smul]
  inner_conj := fun x y => Quotient.inductionOn₂ x y fun a b => by
    show QComplex.conj (τ.eval (E.inner a b)) = τ.eval (E.inner b a)
    rw [← τ.map_star, E.inner_star]
  inner_self_im := fun x => Quotient.inductionOn x fun a => state_inner_im E τ a
  inner_self_nonneg := fun x => Quotient.inductionOn x fun a => state_inner_nonneg E τ a
  inner_self_eq_zero := fun x => Quotient.inductionOn x fun a ha => by
    apply Quotient.sound
    change (τ.eval (E.inner (E.add a (E.neg E.zero)) (E.add a (E.neg E.zero)))).re = QRat.zero
    have hz : E.neg E.zero = E.zero := by
      rw [hm_neg_eq_smulC, hm_smulC_zero]
    rw [hz, hm_add_zero]
    exact ha

private def gnsModMk {B : CStarAlg} (E : HilbertMod B) (τ : State B) :
    E.Carrier → (gnsMod E τ).Carrier :=
  fun x => Quotient.mk (gnsModSetoid E τ) x

private theorem gnsMod_is_pushforward {B : CStarAlg} (E : HilbertMod B) (τ : State B) :
    IsGNSPushforward E τ (gnsMod E τ) (gnsModMk E τ) :=
  ⟨fun h => Quotient.inductionOn (motive := fun q => ∃ x, gnsModMk E τ x = q) h fun x => ⟨x, rfl⟩,
   fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- Self-Hilbert B-module structure on B itself (even grading). -/
private def selfHilbertMod (B : CStarAlg) : HilbertMod B where
  Carrier := B.Carrier
  zero := B.zero
  add := B.add
  neg := B.neg
  smulC := B.smul
  smulB := B.mul
  grading := id
  inner := fun a b => B.mul (B.star a) b
  add_assoc := B.add_assoc
  add_comm := B.add_comm
  zero_add := B.zero_add
  add_neg := B.add_neg
  smulC_one := B.smul_one
  smulC_add := B.smul_add
  add_smulC := B.add_smul
  smulC_mul_assoc := B.smul_mul_assoc
  smulB_one := B.mul_one
  smulB_add_left := B.right_distrib
  smulB_add_right := B.left_distrib
  smulB_mul := fun x a b => (B.mul_assoc x a b).symm
  smulB_smulC := B.smul_mul_left
  smulB_smulC_right := B.smul_mul_right
  grading_add := fun _ _ => rfl
  grading_smulC := fun _ _ => rfl
  grading_smulB := fun _ _ => rfl
  grading_invol := fun _ => rfl
  grading_unitary := fun _ _ => rfl
  inner_add_right := fun a b c => B.left_distrib (B.star a) b c
  inner_smulC_right := fun c a b => B.smul_mul_right c (B.star a) b
  inner_smulB_right := fun a b c => (B.mul_assoc (B.star a) b c).symm
  inner_star := fun a b => by rw [B.star_mul, B.star_invol]
  inner_pos := B.pos_star_mul
  inner_eq_zero := fun a h => by
    have hns : B.normSq (B.mul (B.star a) a) = QRat.zero := (B.normSq_zero_iff _).mpr h
    rw [B.normSq_cstar] at hns
    exact (B.normSq_zero_iff a).mp (qrat_sq_eq_zero hns)
  cauchy_bound := fun y => by
    refine ⟨B.normSq (B.star y), B.normSq_nonneg _, fun z => ?_⟩
    have hpos := B.star_mul_le_normSq (B.star y)
    rw [B.star_invol] at hpos
    have hconj := B.pos_conj _ z hpos
    rw [B.left_distrib, B.right_distrib, B.smul_mul_right, B.smul_mul_left,
        B.mul_one, cs_mul_neg, cs_neg_mul] at hconj
    have heq : B.mul (B.mul (B.star z) (B.mul y (B.star y))) z =
        B.mul (B.star (B.mul (B.star y) z)) (B.mul (B.star y) z) := by
      rw [B.star_mul, B.star_invol, ← B.mul_assoc (B.star z) y, B.mul_assoc (B.mul (B.star z) y)]
    rw [heq] at hconj
    exact hconj

private def pushOp {B : CStarAlg} (E : HilbertMod B) (τ : State B)
    (T : AdjointableOp E) : BoundedOp (gnsMod E τ) where
  toFun := fun x => Quotient.liftOn (s := gnsModSetoid E τ) x
    (fun a => gnsModMk E τ (T.toFun a))
    fun x1 x2 hx => by
      apply Quotient.sound
      change (τ.eval (E.inner (E.add (T.toFun x1) (E.neg (T.toFun x2)))
        (E.add (T.toFun x1) (E.neg (T.toFun x2))))).re = QRat.zero
      have hlin : E.add (T.toFun x1) (E.neg (T.toFun x2)) = T.toFun (E.add x1 (E.neg x2)) := by
        rw [T.map_add, hm_neg_eq_smulC, hm_neg_eq_smulC, T.map_smulC]
      rw [hlin]
      obtain ⟨C, _, hC⟩ := T.bounded
      have hle := state_le_of_pos_sub τ (hC (E.add x1 (E.neg x2)))
      rw [τ.map_smul] at hle
      have hre : (QComplex.mul (QComplex.ofRat C)
          (τ.eval (E.inner (E.add x1 (E.neg x2)) (E.add x1 (E.neg x2))))).re = QRat.zero := by
        change QRat.add (QRat.mul C (τ.eval _).re) (QRat.neg (QRat.mul QRat.zero _)) = QRat.zero
        rw [hx, qrat_mul_zero, qrat_zero_mul, qrat_neg_zero, qrat_add_zero]
      rw [hre] at hle
      exact qrat_le_antisymm hle (state_inner_nonneg E τ _)
  adj := fun x => Quotient.liftOn (s := gnsModSetoid E τ) x
    (fun a => gnsModMk E τ (T.adj a))
    fun x1 x2 hx => by
      apply Quotient.sound
      change (τ.eval (E.inner (E.add (T.adj x1) (E.neg (T.adj x2)))
        (E.add (T.adj x1) (E.neg (T.adj x2))))).re = QRat.zero
      have hsub : ∀ z, τ.eval (E.inner z (E.add (T.adj x1) (E.neg (T.adj x2)))) = QComplex.zero := by
        intro z
        rw [E.inner_add_right, hm_inner_neg_right, ← T.adj_spec, ← T.adj_spec,
            ← hm_inner_neg_right, ← E.inner_add_right]
        exact state_null_inner_right E τ hx (T.toFun z)
      exact congrArg QComplex.re (hsub (E.add (T.adj x1) (E.neg (T.adj x2))))
  map_add := fun x y => Quotient.inductionOn₂ (s₁ := gnsModSetoid E τ) (s₂ := gnsModSetoid E τ)
    x y fun a b => congrArg (gnsModMk E τ) (T.map_add a b)
  map_smul := fun c x => Quotient.inductionOn (s := gnsModSetoid E τ)
    x fun a => congrArg (gnsModMk E τ) (T.map_smulC c a)
  adj_spec := fun x y => Quotient.inductionOn₂ (s₁ := gnsModSetoid E τ) (s₂ := gnsModSetoid E τ)
    x y fun a b => by
      show τ.eval (E.inner (T.toFun a) b) = τ.eval (E.inner a (T.adj b))
      rw [T.adj_spec]
  bounded := by
    obtain ⟨C, hC0, hC⟩ := T.bounded
    refine ⟨C, hC0, fun x => Quotient.inductionOn (s := gnsModSetoid E τ) x fun a => ?_⟩
    have hle := state_le_of_pos_sub τ (hC a)
    rw [τ.map_smul] at hle
    have hre : (QComplex.mul (QComplex.ofRat C) (τ.eval (E.inner a a))).re =
        QRat.mul C (τ.eval (E.inner a a)).re := by
      change QRat.add (QRat.mul C (τ.eval (E.inner a a)).re)
        (QRat.neg (QRat.mul QRat.zero _)) = _
      rw [qrat_zero_mul, qrat_neg_zero, qrat_add_zero]
    rw [hre] at hle
    exact hle

/-- Left multiplication by a on selfHilbertMod B is adjointable. -/
private def leftMulOp (B : CStarAlg) (a : B.Carrier) : AdjointableOp (selfHilbertMod B) where
  toFun := fun b => B.mul a b
  adj := fun b => B.mul (B.star a) b
  map_add := fun x y => B.left_distrib a x y
  map_smulC := fun c x => B.smul_mul_right c a x
  map_smulB := fun x b => (B.mul_assoc a x b).symm
  adj_spec := fun (x y : B.Carrier) => by
    change B.mul (B.star (B.mul a x)) y = B.mul (B.star x) (B.mul (B.star a) y)
    rw [B.star_mul, B.mul_assoc]
  bounded := ⟨B.normSq a, B.normSq_nonneg a, fun (x : B.Carrier) => by
    change B.IsPos (B.add (B.smul (QComplex.ofRat (B.normSq a)) (B.mul (B.star x) x))
      (B.neg (B.mul (B.star (B.mul a x)) (B.mul a x))))
    have hconj := B.pos_conj _ x (B.star_mul_le_normSq a)
    rw [B.left_distrib, B.right_distrib, B.smul_mul_right, B.smul_mul_left,
        B.mul_one, cs_mul_neg, cs_neg_mul] at hconj
    have heq : B.mul (B.mul (B.star x) (B.mul (B.star a) a)) x =
        B.mul (B.star (B.mul a x)) (B.mul a x) := by
      rw [B.star_mul, ← B.mul_assoc (B.star x) (B.star a), B.mul_assoc (B.mul (B.star x) (B.star a))]
    rw [heq] at hconj
    exact hconj⟩

private def gnsAlg (B : CStarAlg) (τ : State B) : PreHilbert :=
  gnsMod (selfHilbertMod B) τ

private def gnsAlgMk (B : CStarAlg) (τ : State B) : B.Carrier → (gnsAlg B τ).Carrier :=
  gnsModMk (selfHilbertMod B) τ

private theorem gnsAlg_is_gns (B : CStarAlg) (τ : State B) :
    IsGNSOfAlg B τ (gnsAlg B τ) (gnsAlgMk B τ) :=
  ⟨fun h => Quotient.inductionOn (s := gnsModSetoid (selfHilbertMod B) τ) h fun b => ⟨b, rfl⟩,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private def gnsAlgRep (B : CStarAlg) (τ : State B) : StarRep B (gnsAlg B τ) where
  act := fun a => pushOp (selfHilbertMod B) τ (leftMulOp B a)
  act_one := fun v => Quotient.inductionOn (s := gnsModSetoid (selfHilbertMod B) τ) v fun b =>
    congrArg (gnsAlgMk B τ) (B.one_mul b)
  act_add := fun a b v => Quotient.inductionOn (s := gnsModSetoid (selfHilbertMod B) τ) v fun c =>
    congrArg (gnsAlgMk B τ) (B.right_distrib a b c)
  act_smul := fun c a v => Quotient.inductionOn (s := gnsModSetoid (selfHilbertMod B) τ) v fun b =>
    congrArg (gnsAlgMk B τ) (B.smul_mul_left c a b)
  act_mul := fun a b v => Quotient.inductionOn (s := gnsModSetoid (selfHilbertMod B) τ) v fun c =>
    congrArg (gnsAlgMk B τ) (B.mul_assoc a b c)
  act_star := fun _ v => Quotient.inductionOn (s := gnsModSetoid (selfHilbertMod B) τ) v fun _ => rfl
  act_pos := fun a v ha => Quotient.inductionOn (s := gnsModSetoid (selfHilbertMod B) τ) v fun (b : B.Carrier) => by
    show (τ.eval (B.mul (B.star b) (B.mul a b))).im = QRat.zero ∧
      QRat.le QRat.zero (τ.eval (B.mul (B.star b) (B.mul a b))).re
    have hpos := B.pos_conj a b ha
    rw [B.mul_assoc] at hpos
    exact ⟨τ.pos_im _ hpos, τ.pos_re _ hpos⟩

/-- Part (3): GNS pushforward H_τ(E) is unitarily equivalent to E ⊗_{π_τ} L²(B, τ). -/
private theorem part3_gns_tensor_equiv (B : CStarAlg) (τ : State B) (E : HilbertMod B) :
    ∃ (L2 Hτ : PreHilbert) (ι : B.Carrier → L2.Carrier) (πτ : StarRep B L2)
      (Φτ : E.Carrier → Hτ.Carrier) (Ψ : E.Carrier → L2.Carrier → Hτ.Carrier),
      IsGNSOfAlg B τ L2 ι ∧
      (∀ a b, (πτ.act a).toFun (ι b) = ι (B.mul a b)) ∧
      IsGNSPushforward E τ Hτ Φτ ∧
      IsInternalTensorProd E L2 πτ Hτ Ψ ∧
      (∀ x b, Ψ x (ι b) = Φτ (E.smulB x b)) ∧
      (∀ (T : AdjointableOp E), ∃ (Tτ : BoundedOp Hτ),
        (∀ x, Tτ.toFun (Φτ x) = Φτ (T.toFun x)) ∧
        (∀ x v, Tτ.toFun (Ψ x v) = Ψ (T.toFun x) v)) := by
  let L2 := gnsAlg B τ
  let Hτ := gnsMod E τ
  let ι := gnsAlgMk B τ
  let πτ := gnsAlgRep B τ
  let Φτ := gnsModMk E τ
  let Ψ : E.Carrier → (gnsAlg B τ).Carrier → (gnsMod E τ).Carrier := fun x v =>
    Quotient.liftOn (s := gnsModSetoid (selfHilbertMod B) τ) v
      (fun b => gnsModMk E τ (E.smulB x b))
      fun (b1 b2 : B.Carrier) hb => by
        apply Quotient.sound
        change (τ.eval (E.inner (E.add (E.smulB x b1) (E.neg (E.smulB x b2)))
          (E.add (E.smulB x b1) (E.neg (E.smulB x b2))))).re = QRat.zero
        have hdiff : E.add (E.smulB x b1) (E.neg (E.smulB x b2)) =
            E.smulB x (B.add b1 (B.neg b2)) := by
          rw [E.smulB_add_right, hm_smulB_neg_right]
        rw [hdiff]
        obtain ⟨C, _, hC⟩ := B.pos_upper_bound (E.inner x x) (E.inner_pos x)
        have hconj := B.pos_conj _ (B.add b1 (B.neg b2)) hC
        rw [B.left_distrib (B.star (B.add b1 (B.neg b2))), B.right_distrib,
            B.smul_mul_right, B.smul_mul_left, B.mul_one, cs_mul_neg, cs_neg_mul] at hconj
        have heq : B.mul (B.mul (B.star (B.add b1 (B.neg b2))) (E.inner x x)) (B.add b1 (B.neg b2)) =
            E.inner (E.smulB x (B.add b1 (B.neg b2))) (E.smulB x (B.add b1 (B.neg b2))) := by
          rw [hm_inner_smulB_left, E.inner_smulB_right, B.mul_assoc]
        rw [heq] at hconj
        have hle := state_le_of_pos_sub τ hconj
        rw [τ.map_smul] at hle
        have hre : (QComplex.mul (QComplex.ofRat C)
            (τ.eval (B.mul (B.star (B.add b1 (B.neg b2))) (B.add b1 (B.neg b2))))).re = QRat.zero := by
          change (τ.eval (B.mul (B.star (B.add b1 (B.neg b2))) (B.add b1 (B.neg b2)))).re = QRat.zero at hb
          change QRat.add (QRat.mul C (τ.eval _).re) (QRat.neg (QRat.mul QRat.zero _)) = QRat.zero
          rw [hb, qrat_mul_zero, qrat_zero_mul, qrat_neg_zero, qrat_add_zero]
        rw [hre] at hle
        exact qrat_le_antisymm hle (state_inner_nonneg E τ _)
  refine ⟨L2, Hτ, ι, πτ, Φτ, Ψ, gnsAlg_is_gns B τ, fun _ _ => rfl, gnsMod_is_pushforward E τ,
    ?_, fun _ _ => rfl, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      refine Quotient.inductionOn (s := gnsModSetoid E τ) h fun x => ?_
      refine ⟨[(x, ι B.one)], ?_⟩
      change Φτ x = Hτ.add (Φτ (E.smulB x B.one)) Hτ.zero
      rw [E.smulB_one, ph_add_zero]
    · intro x y v
      refine Quotient.inductionOn (s := gnsModSetoid (selfHilbertMod B) τ) v fun b =>
        congrArg Φτ (E.smulB_add_left x y b)
    · intro x v w
      refine Quotient.inductionOn₂ (s₁ := gnsModSetoid (selfHilbertMod B) τ)
        (s₂ := gnsModSetoid (selfHilbertMod B) τ) v w fun b1 b2 =>
        congrArg Φτ (E.smulB_add_right x b1 b2)
    · intro c x v
      refine Quotient.inductionOn (s := gnsModSetoid (selfHilbertMod B) τ) v fun b =>
        congrArg Φτ (E.smulB_smulC c x b)
    · intro c x v
      refine Quotient.inductionOn (s := gnsModSetoid (selfHilbertMod B) τ) v fun b =>
        congrArg Φτ (E.smulB_smulC_right c x b)
    · intro x b v
      refine Quotient.inductionOn (s := gnsModSetoid (selfHilbertMod B) τ) v fun c =>
        congrArg Φτ (E.smulB_mul x b c).symm
    · intro x v
      refine Quotient.inductionOn (s := gnsModSetoid (selfHilbertMod B) τ) v fun b =>
        congrArg Φτ (E.grading_smulB x b)
    · intro x y v w
      refine Quotient.inductionOn₂ (s₁ := gnsModSetoid (selfHilbertMod B) τ)
        (s₂ := gnsModSetoid (selfHilbertMod B) τ) v w fun (b1 b2 : B.Carrier) => ?_
      show τ.eval (E.inner (E.smulB x b1) (E.smulB y b2)) =
        τ.eval (B.mul (B.star b1) (B.mul (E.inner x y) b2))
      rw [hm_inner_smulB_left, E.inner_smulB_right]
  · intro T
    refine ⟨pushOp E τ T, fun _ => rfl, fun x v => ?_⟩
    refine Quotient.inductionOn (s := gnsModSetoid (selfHilbertMod B) τ) v fun b =>
      congrArg Φτ (T.map_smulB x b)


/-! ## Section 4: Orthogonal Projections, Constructive Gram-Schmidt, Bessel's Inequality, and Part (4a)/(4c) -/

private def qratOfNat : Nat → QRat
  | 0 => QRat.zero
  | n + 1 => QRat.add (qratOfNat n) QRat.one

private theorem qrat_ofNat_eq_mk (n : Nat) :
    qratOfNat n = QRat.mk (Int.ofNat n) 1 Nat.zero_lt_one := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change QRat.add (qratOfNat k) QRat.one = _
    rw [ih]
    apply qrat_mk_eq
    change (Int.ofNat k * 1 + 1 * 1) * 1 = Int.ofNat (k + 1) * (1 * 1)
    simp only [Int.ofNat_eq_natCast]
    omega

private theorem qrat_ofNat_le_iff (m n : Nat) :
    QRat.le (qratOfNat m) (qratOfNat n) ↔ m ≤ n := by
  rw [qrat_ofNat_eq_mk, qrat_ofNat_eq_mk]
  change Int.ofNat m * 1 ≤ Int.ofNat n * 1 ↔ m ≤ n
  simp only [Int.ofNat_eq_natCast]
  omega

private theorem qrat_not_add_half_le (n : Nat) :
    ¬ QRat.le (QRat.add (qratOfNat n) qratHalf) (qratOfNat n) := by
  rw [qrat_ofNat_eq_mk]
  unfold qratHalf
  intro h
  change (Int.ofNat n * 2 + 1 * 1) * 1 ≤ Int.ofNat n * (1 * 2) at h
  simp only [Int.ofNat_eq_natCast] at h
  omega

private theorem qrat_mul_half_two_add_one (n : Nat) :
    QRat.mul qratHalf (qratOfNat (2 * n + 1)) = QRat.add (qratOfNat n) qratHalf := by
  rw [qrat_ofNat_eq_mk, qrat_ofNat_eq_mk]
  unfold qratHalf
  apply qrat_mk_eq
  change (1 * Int.ofNat (2 * n + 1)) * (1 * 2) = (Int.ofNat n * 2 + 1 * 1) * (2 * 1)
  simp only [Int.ofNat_eq_natCast]
  omega

private def qratListSum : List QRat → QRat
  | [] => QRat.zero
  | x :: xs => QRat.add x (qratListSum xs)

private theorem qratListSum_map_const_one {α : Type} (l : List α) :
    qratListSum (l.map fun _ => QRat.one) = qratOfNat l.length := by
  induction l with
  | nil => rfl
  | cons _ rest ih =>
    change QRat.add QRat.one (qratListSum (rest.map fun _ => QRat.one)) =
      QRat.add (qratOfNat rest.length) QRat.one
    rw [ih, qrat_add_comm]

private theorem qratListSum_map_const {α : Type} (c : QRat) (l : List α) :
    qratListSum (l.map fun _ => c) = QRat.mul c (qratOfNat l.length) := by
  induction l with
  | nil =>
    change QRat.zero = QRat.mul c QRat.zero
    rw [qrat_mul_zero]
  | cons _ rest ih =>
    change QRat.add c (qratListSum (rest.map fun _ => c)) =
      QRat.mul c (QRat.add (qratOfNat rest.length) QRat.one)
    rw [ih, qrat_left_distrib, qrat_mul_one, qrat_add_comm]

private theorem qratListSum_le_of_pointwise {α : Type} (f g : α → QRat) (l : List α)
    (h : ∀ x ∈ l, QRat.le (f x) (g x)) :
    QRat.le (qratListSum (l.map f)) (qratListSum (l.map g)) := by
  induction l with
  | nil => exact qrat_le_refl QRat.zero
  | cons a rest ih =>
    exact qrat_add_le_add (h a (List.Mem.head _))
      (ih (fun x hx => h x (List.Mem.tail _ hx)))

private theorem qratListSum_add {α : Type} (f g : α → QRat) (l : List α) :
    qratListSum (l.map fun x => QRat.add (f x) (g x)) =
      QRat.add (qratListSum (l.map f)) (qratListSum (l.map g)) := by
  induction l with
  | nil =>
    change QRat.zero = QRat.add QRat.zero QRat.zero
    rw [qrat_add_zero]
  | cons a rest ih =>
    change QRat.add (QRat.add (f a) (g a)) _ =
      QRat.add (QRat.add (f a) _) (QRat.add (g a) _)
    rw [ih, qrat_add_assoc, ← qrat_add_assoc (g a), qrat_add_comm (g a),
        qrat_add_assoc, qrat_add_assoc]

private theorem qratListSum_comm {α β : Type} (f : α → β → QRat) (as : List α) (bs : List β) :
    qratListSum (as.map fun a => qratListSum (bs.map fun b => f a b)) =
      qratListSum (bs.map fun b => qratListSum (as.map fun a => f a b)) := by
  induction as with
  | nil =>
    change QRat.zero = qratListSum (bs.map fun _ => QRat.zero)
    rw [qratListSum_map_const, qrat_zero_mul]
  | cons a rest ih =>
    change QRat.add (qratListSum (bs.map fun b => f a b)) _ =
      qratListSum (bs.map fun b => QRat.add (f a b) (qratListSum (rest.map fun x => f x b)))
    rw [ih, qratListSum_add]

private theorem qratListSum_mul_left {α : Type} (c : QRat) (f : α → QRat) (l : List α) :
    qratListSum (l.map fun x => QRat.mul c (f x)) = QRat.mul c (qratListSum (l.map f)) := by
  induction l with
  | nil =>
    change QRat.zero = QRat.mul c QRat.zero
    rw [qrat_mul_zero]
  | cons a rest ih =>
    change QRat.add (QRat.mul c (f a)) _ = QRat.mul c (QRat.add (f a) _)
    rw [ih, qrat_left_distrib]

private def IsOrthogList (H : PreHilbert) : List H.Carrier → Prop
  | [] => True
  | u :: rest =>
      QRat.lt QRat.zero (H.inner u u).re ∧
      (∀ v ∈ rest, H.inner u v = QComplex.zero) ∧
      IsOrthogList H rest

private theorem isOrthogList_pos {H : PreHilbert} {gs : List H.Carrier}
    (hg : IsOrthogList H gs) : ∀ u ∈ gs, QRat.lt QRat.zero (H.inner u u).re := by
  induction gs with
  | nil => intro _ h; cases h
  | cons a rest ih =>
    intro u hu
    cases hu with
    | head => exact hg.1
    | tail _ hm => exact ih hg.2.2 u hm

private def orthProj (H : PreHilbert) : List H.Carrier → H.Carrier → H.Carrier
  | [], _ => H.zero
  | u :: rest, x =>
      H.add (H.smul (QComplex.mul (QComplex.ofRat (qratInv (H.inner u u).re)) (H.inner u x)) u)
        (orthProj H rest x)

private def orthRem (H : PreHilbert) (gs : List H.Carrier) (x : H.Carrier) : H.Carrier :=
  H.add x (H.neg (orthProj H gs x))

private def besselSum (H : PreHilbert) : List H.Carrier → H.Carrier → QRat
  | [], _ => QRat.zero
  | u :: rest, x =>
      QRat.add (QRat.mul (qratInv (H.inner u u).re) (qcNormSq (H.inner u x)))
        (besselSum H rest x)

private theorem ph_inner_self_eq_ofRat (H : PreHilbert) (u : H.Carrier) :
    H.inner u u = QComplex.ofRat (H.inner u u).re :=
  qc_ext rfl (H.inner_self_im u)

private theorem ph_inner_orthProj_zero_of_orthog {H : PreHilbert} {gs : List H.Carrier}
    {w : H.Carrier} (hw : ∀ u ∈ gs, H.inner w u = QComplex.zero) (x : H.Carrier) :
    H.inner w (orthProj H gs x) = QComplex.zero := by
  induction gs with
  | nil => exact ph_inner_zero_right H w
  | cons u rest ih =>
    change H.inner w (H.add (H.smul _ u) (orthProj H rest x)) = QComplex.zero
    rw [H.inner_add_right, H.inner_smul_right, hw u (List.Mem.head _), qc_mul_zero,
        ih (fun v hv => hw v (List.Mem.tail _ hv)), qc_add_zero]

private theorem orthProj_inner_mem {H : PreHilbert} {gs : List H.Carrier}
    (hg : IsOrthogList H gs) (x : H.Carrier) :
    ∀ u ∈ gs, H.inner u (orthProj H gs x) = H.inner u x := by
  induction gs with
  | nil => intro _ h; cases h
  | cons v rest ih =>
    intro u hu
    cases hu with
    | head =>
      change H.inner v (H.add (H.smul _ v) (orthProj H rest x)) = H.inner v x
      rw [H.inner_add_right, H.inner_smul_right,
          ph_inner_orthProj_zero_of_orthog hg.2.1 x, qc_add_zero,
          qc_mul_comm (QComplex.mul _ _), ← qc_mul_assoc]
      have hvv : QComplex.mul (H.inner v v) (QComplex.ofRat (qratInv (H.inner v v).re)) = QComplex.one := by
        let r := (H.inner v v).re
        have hr : H.inner v v = QComplex.ofRat r := ph_inner_self_eq_ofRat H v
        change QComplex.mul (H.inner v v) (QComplex.ofRat (qratInv r)) = QComplex.one
        rw [hr, ← qc_ofRat_mul, qrat_mul_inv (fun h => hg.1.2 h.symm)]
        rfl
      rw [hvv, qc_one_mul]
    | tail _ hm =>
      change H.inner u (H.add (H.smul _ v) (orthProj H rest x)) = H.inner u x
      have huv : H.inner u v = QComplex.zero := by
        rw [← H.inner_conj, hg.2.1 u hm]
        exact qc_ext rfl qrat_neg_zero
      rw [H.inner_add_right, H.inner_smul_right, huv, qc_mul_zero, qc_zero_add]
      exact ih hg.2.2 u hm

private theorem orthRem_inner_mem {H : PreHilbert} {gs : List H.Carrier}
    (hg : IsOrthogList H gs) (x : H.Carrier) :
    ∀ u ∈ gs, H.inner u (orthRem H gs x) = QComplex.zero := by
  intro u hu
  unfold orthRem
  rw [H.inner_add_right, ph_inner_neg_right, orthProj_inner_mem hg x u hu, qc_add_neg]

private theorem orthProj_inner_orthRem {H : PreHilbert} {gs : List H.Carrier}
    (hg : IsOrthogList H gs) (x : H.Carrier) :
    H.inner (orthProj H gs x) (orthRem H gs x) = QComplex.zero := by
  have hgen : ∀ (ls : List H.Carrier), (∀ u ∈ ls, H.inner u (orthRem H gs x) = QComplex.zero) →
      H.inner (orthProj H ls x) (orthRem H gs x) = QComplex.zero := by
    intro ls hls
    induction ls with
    | nil => exact ph_inner_zero_left H _
    | cons u rest ih =>
      change H.inner (H.add (H.smul _ u) (orthProj H rest x)) (orthRem H gs x) = QComplex.zero
      rw [ph_inner_add_left, ph_inner_smul_left, hls u (List.Mem.head _), qc_mul_zero,
          ih (fun v hv => hls v (List.Mem.tail _ hv)), qc_add_zero]
  exact hgen gs (orthRem_inner_mem hg x)

private theorem orthProj_inner_x {H : PreHilbert} {gs : List H.Carrier} (x : H.Carrier) :
    H.inner (orthProj H gs x) x = QComplex.ofRat (besselSum H gs x) := by
  induction gs with
  | nil =>
    change H.inner H.zero x = QComplex.zero
    exact ph_inner_zero_left H x
  | cons u rest ih =>
    change H.inner (H.add (H.smul _ u) (orthProj H rest x)) x =
      QComplex.ofRat (QRat.add _ (besselSum H rest x))
    rw [ph_inner_add_left, ph_inner_smul_left, ih, qc_conj_mul, qc_conj_ofRat,
        qc_mul_assoc, qc_mul_conj_self, ← qc_ofRat_mul, ← qc_ofRat_add]

private theorem orthProj_normSq {H : PreHilbert} {gs : List H.Carrier}
    (hg : IsOrthogList H gs) (x : H.Carrier) :
    (H.inner (orthProj H gs x) (orthProj H gs x)).re = besselSum H gs x := by
  have hsplit : x = H.add (orthProj H gs x) (orthRem H gs x) := by
    unfold orthRem
    rw [H.add_comm (orthProj H gs x), H.add_assoc, ph_neg_add, ph_add_zero]
  have h1 : H.inner (orthProj H gs x) x = H.inner (orthProj H gs x) (orthProj H gs x) := by
    have h2 : H.inner (orthProj H gs x) (H.add (orthProj H gs x) (orthRem H gs x)) =
        H.inner (orthProj H gs x) (orthProj H gs x) := by
      rw [H.inner_add_right, orthProj_inner_orthRem hg x, qc_add_zero]
    rw [← hsplit] at h2
    exact h2
  rw [← h1, orthProj_inner_x]; rfl

private theorem pythagoras_orthProj {H : PreHilbert} {gs : List H.Carrier}
    (hg : IsOrthogList H gs) (x : H.Carrier) :
    (H.inner x x).re =
      QRat.add (besselSum H gs x) (H.inner (orthRem H gs x) (orthRem H gs x)).re := by
  have hsplit : x = H.add (orthProj H gs x) (orthRem H gs x) := by
    unfold orthRem
    rw [H.add_comm (orthProj H gs x), H.add_assoc, ph_neg_add, ph_add_zero]
  have h2 : H.inner (orthRem H gs x) (orthProj H gs x) = QComplex.zero := by
    rw [← H.inner_conj, orthProj_inner_orthRem hg x]
    exact qc_ext rfl qrat_neg_zero
  conv => lhs; rw [hsplit]
  rw [ph_inner_add_left, H.inner_add_right, H.inner_add_right,
      orthProj_inner_orthRem hg x, h2, qc_add_zero, qc_zero_add]
  change QRat.add (H.inner (orthProj H gs x) (orthProj H gs x)).re _ = _
  rw [orthProj_normSq hg x]

private theorem bessel_ineq {H : PreHilbert} {gs : List H.Carrier}
    (hg : IsOrthogList H gs) (x : H.Carrier) :
    QRat.le (besselSum H gs x) (H.inner x x).re := by
  rw [pythagoras_orthProj hg x]
  have h := qrat_add_le_add_left (besselSum H gs x) (H.inner_self_nonneg (orthRem H gs x))
  rw [qrat_add_zero] at h
  exact h

private theorem bessel_eq_of_orthRem_zero {H : PreHilbert} {gs : List H.Carrier}
    (hg : IsOrthogList H gs) {x : H.Carrier} (hr : orthRem H gs x = H.zero) :
    besselSum H gs x = (H.inner x x).re := by
  rw [pythagoras_orthProj hg x, hr, ph_inner_zero_left]
  exact (qrat_add_zero _).symm

private def normBesselSum (H : PreHilbert) (gs : List H.Carrier) (x : H.Carrier) : QRat :=
  QRat.mul (qratInv (H.inner x x).re) (besselSum H gs x)

private theorem normBesselSum_eq_listSum (H : PreHilbert) (gs : List H.Carrier) (x : H.Carrier) :
    normBesselSum H gs x =
      qratListSum (gs.map fun u =>
        QRat.mul (qratInv (H.inner x x).re)
          (QRat.mul (qratInv (H.inner u u).re) (qcNormSq (H.inner u x)))) := by
  unfold normBesselSum
  rw [qratListSum_mul_left]
  congr 1
  induction gs with
  | nil => rfl
  | cons u rest ih =>
    change besselSum H (u :: rest) x = QRat.add _ (qratListSum (rest.map _))
    rw [← ih]; rfl

private theorem normBesselSum_le_one {H : PreHilbert} {gs : List H.Carrier}
    (hg : IsOrthogList H gs) {x : H.Carrier} (hx : QRat.lt QRat.zero (H.inner x x).re) :
    QRat.le (normBesselSum H gs x) QRat.one := by
  have h := qrat_mul_le_mul_of_nonneg_left (qrat_inv_pos hx).1 (bessel_ineq hg x)
  rw [qrat_inv_mul (fun h0 => hx.2 h0.symm)] at h
  exact h

private theorem normBesselSum_eq_one_of_orthRem_zero {H : PreHilbert} {gs : List H.Carrier}
    (hg : IsOrthogList H gs) {x : H.Carrier} (hx : QRat.lt QRat.zero (H.inner x x).re)
    (hr : orthRem H gs x = H.zero) :
    normBesselSum H gs x = QRat.one := by
  unfold normBesselSum
  rw [bessel_eq_of_orthRem_zero hg hr, qrat_inv_mul (fun h0 => hx.2 h0.symm)]

private def doubleNormBessel (H : PreHilbert) (us vs : List H.Carrier) : QRat :=
  qratListSum (vs.map fun v => normBesselSum H us v)

private theorem doubleNormBessel_comm (H : PreHilbert) (us vs : List H.Carrier) :
    doubleNormBessel H us vs = doubleNormBessel H vs us := by
  unfold doubleNormBessel
  have h1 : (vs.map fun v => normBesselSum H us v) =
      (vs.map fun v => qratListSum (us.map fun u =>
        QRat.mul (qratInv (H.inner v v).re)
          (QRat.mul (qratInv (H.inner u u).re) (qcNormSq (H.inner u v))))) := by
    induction vs with
    | nil => rfl
    | cons v rest ih =>
      simp only [List.map]
      rw [normBesselSum_eq_listSum, ih]
  have h2 : (us.map fun u => normBesselSum H vs u) =
      (us.map fun u => qratListSum (vs.map fun v =>
        QRat.mul (qratInv (H.inner u u).re)
          (QRat.mul (qratInv (H.inner v v).re) (qcNormSq (H.inner v u))))) := by
    clear h1
    induction us with
    | nil => rfl
    | cons u rest ih =>
      simp only [List.map]
      rw [normBesselSum_eq_listSum, ih]
  rw [h1, h2, qratListSum_comm]
  clear h1 h2
  congr 1
  induction us with
  | nil => rfl
  | cons u rest ih =>
    simp only [List.map]
    rw [ih]
    congr 2
    clear ih
    induction vs with
    | nil => rfl
    | cons v vrest vih =>
      simp only [List.map]
      rw [vih]
      congr 1
      rw [← H.inner_conj u v, qc_normSq_conj, ← qrat_mul_assoc,
          qrat_mul_comm (qratInv (H.inner v v).re), qrat_mul_assoc]

private theorem doubleNormBessel_le_len {H : PreHilbert} {us vs : List H.Carrier}
    (hu : IsOrthogList H us) (hv : IsOrthogList H vs) :
    QRat.le (doubleNormBessel H us vs) (qratOfNat us.length) := by
  rw [doubleNormBessel_comm]
  unfold doubleNormBessel
  rw [← qratListSum_map_const_one us]
  exact qratListSum_le_of_pointwise _ _ us fun u hmem =>
    normBesselSum_le_one hv (isOrthogList_pos hu u hmem)

private theorem orthog_length_le_of_spans {H : PreHilbert} {us vs : List H.Carrier}
    (hu : IsOrthogList H us) (hv : IsOrthogList H vs)
    (hspan : ∀ v ∈ vs, orthRem H us v = H.zero) :
    vs.length ≤ us.length := by
  have heq : doubleNormBessel H us vs = qratOfNat vs.length := by
    unfold doubleNormBessel
    rw [← qratListSum_map_const_one vs]
    congr 1
    induction vs with
    | nil => rfl
    | cons v rest ih =>
      simp only [List.map]
      congr 1
      · exact normBesselSum_eq_one_of_orthRem_zero hu hv.1 (hspan v (List.Mem.head _))
      · exact ih hv.2.2 (fun w hw => hspan w (List.Mem.tail _ hw))
  have hle := doubleNormBessel_le_len hu hv
  rw [heq] at hle
  exact (qrat_ofNat_le_iff vs.length us.length).mp hle

private def gramSchmidt (H : PreHilbert) : List H.Carrier → List H.Carrier
  | [] => []
  | v :: rest =>
      let gs := gramSchmidt H rest
      let r := orthRem H gs v
      match qratDecEq (H.inner r r).re QRat.zero with
      | isTrue _ => gs
      | isFalse _ => r :: gs

private theorem gramSchmidt_isOrthog (H : PreHilbert) (vs : List H.Carrier) :
    IsOrthogList H (gramSchmidt H vs) := by
  induction vs with
  | nil => trivial
  | cons v rest ih =>
    unfold gramSchmidt
    dsimp only
    cases hdec : qratDecEq (H.inner (orthRem H (gramSchmidt H rest) v)
        (orthRem H (gramSchmidt H rest) v)).re QRat.zero with
    | isTrue _ => exact ih
    | isFalse hne =>
      refine ⟨⟨H.inner_self_nonneg _, fun h0 => hne h0.symm⟩, ?_, ih⟩
      intro u hu
      rw [← H.inner_conj, orthRem_inner_mem ih v u hu]
      exact qc_ext rfl qrat_neg_zero

private theorem orthProj_add (H : PreHilbert) (gs : List H.Carrier) (x y : H.Carrier) :
    orthProj H gs (H.add x y) = H.add (orthProj H gs x) (orthProj H gs y) := by
  induction gs with
  | nil => exact (H.zero_add H.zero).symm
  | cons u rest ih =>
    change H.add (H.smul _ u) (orthProj H rest (H.add x y)) =
      H.add (H.add (H.smul _ u) (orthProj H rest x)) (H.add (H.smul _ u) (orthProj H rest y))
    rw [H.inner_add_right, qc_left_distrib, H.add_smul, ih]
    let a := H.smul (QComplex.mul (QComplex.ofRat (qratInv (H.inner u u).re)) (H.inner u x)) u
    let b := H.smul (QComplex.mul (QComplex.ofRat (qratInv (H.inner u u).re)) (H.inner u y)) u
    change H.add (H.add a b) (H.add (orthProj H rest x) (orthProj H rest y)) =
      H.add (H.add a (orthProj H rest x)) (H.add b (orthProj H rest y))
    rw [H.add_assoc, ← H.add_assoc b, H.add_comm b (orthProj H rest x),
        H.add_assoc, H.add_assoc]

private theorem orthProj_smul (H : PreHilbert) (gs : List H.Carrier) (c : QComplex) (x : H.Carrier) :
    orthProj H gs (H.smul c x) = H.smul c (orthProj H gs x) := by
  induction gs with
  | nil => exact (ph_smul_zero H c).symm
  | cons u rest ih =>
    change H.add (H.smul _ u) (orthProj H rest (H.smul c x)) =
      H.smul c (H.add (H.smul _ u) (orthProj H rest x))
    rw [H.inner_smul_right, ← qc_mul_assoc, qc_mul_comm (QComplex.ofRat _) c,
        qc_mul_assoc, H.smul_mul_assoc, H.smul_add, ih]

private theorem orthRem_add (H : PreHilbert) (gs : List H.Carrier) (x y : H.Carrier) :
    orthRem H gs (H.add x y) = H.add (orthRem H gs x) (orthRem H gs y) := by
  unfold orthRem
  rw [orthProj_add, ph_neg_eq_smul, H.smul_add, ← ph_neg_eq_smul, ← ph_neg_eq_smul,
      H.add_assoc, ← H.add_assoc y, H.add_comm y (H.neg (orthProj H gs x)),
      H.add_assoc, H.add_assoc]

private theorem orthRem_smul (H : PreHilbert) (gs : List H.Carrier) (c : QComplex) (x : H.Carrier) :
    orthRem H gs (H.smul c x) = H.smul c (orthRem H gs x) := by
  unfold orthRem
  rw [orthProj_smul, H.smul_add, ph_neg_eq_smul, ph_neg_eq_smul,
      ← H.smul_mul_assoc, ← H.smul_mul_assoc, qc_mul_comm c]

private theorem orthRem_zero (H : PreHilbert) (gs : List H.Carrier) :
    orthRem H gs H.zero = H.zero := by
  have h := orthRem_smul H gs QComplex.zero H.zero
  rw [ph_zero_smul, ph_zero_smul] at h
  exact h

private theorem orthRem_cons_eq_zero_of_tail {H : PreHilbert} {r : H.Carrier} {gs : List H.Carrier}
    (horth : ∀ u ∈ gs, H.inner r u = QComplex.zero)
    {x : H.Carrier} (hx : orthRem H gs x = H.zero) :
    orthRem H (r :: gs) x = H.zero := by
  have hsplit : x = orthProj H gs x := by
    have h1 : H.add (orthRem H gs x) (orthProj H gs x) = x := by
      unfold orthRem
      rw [H.add_assoc, ph_neg_add, ph_add_zero]
    rw [hx, H.zero_add] at h1
    exact h1.symm
  have hrx : H.inner r x = QComplex.zero := by
    rw [hsplit]
    exact ph_inner_orthProj_zero_of_orthog horth x
  unfold orthRem
  change H.add x (H.neg (H.add (H.smul (QComplex.mul _ (H.inner r x)) r) (orthProj H gs x))) = H.zero
  rw [hrx, qc_mul_zero, ph_zero_smul, H.zero_add]
  exact hx

private theorem orthRem_head_eq_zero {H : PreHilbert} {r : H.Carrier} {gs : List H.Carrier}
    (hr : QRat.lt QRat.zero (H.inner r r).re)
    (horth : ∀ u ∈ gs, H.inner r u = QComplex.zero) :
    orthRem H (r :: gs) r = H.zero := by
  have hproj : orthProj H gs r = H.zero := by
    have hinner : ∀ u ∈ gs, H.inner u r = QComplex.zero := by
      intro u hu
      rw [← H.inner_conj, horth u hu]
      exact qc_ext rfl qrat_neg_zero
    induction gs with
    | nil => rfl
    | cons u rest ih =>
      change H.add (H.smul (QComplex.mul _ (H.inner u r)) u) (orthProj H rest r) = H.zero
      rw [hinner u (List.Mem.head _), qc_mul_zero, ph_zero_smul, H.zero_add]
      exact ih (fun v hv => horth v (List.Mem.tail _ hv))
        (fun v hv => hinner v (List.Mem.tail _ hv))
  unfold orthRem
  change H.add r (H.neg (H.add (H.smul _ r) (orthProj H gs r))) = H.zero
  rw [hproj, ph_add_zero]
  have hrr : QComplex.mul (QComplex.ofRat (qratInv (H.inner r r).re)) (H.inner r r) = QComplex.one := by
    let q := (H.inner r r).re
    have hq : H.inner r r = QComplex.ofRat q := ph_inner_self_eq_ofRat H r
    change QComplex.mul (QComplex.ofRat (qratInv q)) (H.inner r r) = QComplex.one
    rw [hq, ← qc_ofRat_mul, qrat_inv_mul (fun h0 => hr.2 h0.symm)]
    rfl
  rw [hrr, H.smul_one, H.add_neg]

private theorem gramSchmidt_spans_mem (H : PreHilbert) (vs : List H.Carrier) :
    ∀ v ∈ vs, orthRem H (gramSchmidt H vs) v = H.zero := by
  induction vs with
  | nil => intro _ h; cases h
  | cons a rest ih =>
    intro v hv
    have hgs := gramSchmidt_isOrthog H rest
    unfold gramSchmidt
    dsimp only
    cases hdec : qratDecEq (H.inner (orthRem H (gramSchmidt H rest) a)
        (orthRem H (gramSchmidt H rest) a)).re QRat.zero with
    | isTrue heq =>
      cases hv with
      | head => exact H.inner_self_eq_zero _ heq
      | tail _ hm => exact ih v hm
    | isFalse hne =>
      have hr : QRat.lt QRat.zero (H.inner (orthRem H (gramSchmidt H rest) a)
          (orthRem H (gramSchmidt H rest) a)).re :=
        ⟨H.inner_self_nonneg _, fun h0 => hne h0.symm⟩
      have horth : ∀ u ∈ gramSchmidt H rest,
          H.inner (orthRem H (gramSchmidt H rest) a) u = QComplex.zero := by
        intro u hu
        rw [← H.inner_conj, orthRem_inner_mem hgs a u hu]
        exact qc_ext rfl qrat_neg_zero
      cases hv with
      | head =>
        have hsplit : a = H.add (orthProj H (gramSchmidt H rest) a)
            (orthRem H (gramSchmidt H rest) a) := by
          unfold orthRem
          rw [H.add_comm (orthProj H (gramSchmidt H rest) a), H.add_assoc, ph_neg_add, ph_add_zero]
        have hproj0 : orthRem H (gramSchmidt H rest) (orthProj H (gramSchmidt H rest) a) = H.zero := by
          have hsub : orthRem H (gramSchmidt H rest) a =
              H.add (orthRem H (gramSchmidt H rest) (orthProj H (gramSchmidt H rest) a))
                (orthRem H (gramSchmidt H rest) (orthRem H (gramSchmidt H rest) a)) := by
            conv => lhs; arg 3; rw [hsplit]
            rw [orthRem_add]
          have hr_rem : orthRem H (gramSchmidt H rest) (orthRem H (gramSchmidt H rest) a) =
              orthRem H (gramSchmidt H rest) a := by
            have h0 : orthProj H (gramSchmidt H rest) (orthRem H (gramSchmidt H rest) a) = H.zero := by
              have hgen : ∀ (ls : List H.Carrier) (w : H.Carrier),
                  (∀ u ∈ ls, H.inner u w = QComplex.zero) → orthProj H ls w = H.zero := by
                intro ls w hmem
                induction ls with
                | nil => rfl
                | cons u rs rih =>
                  change H.add (H.smul (QComplex.mul _ (H.inner u w)) u) (orthProj H rs w) = H.zero
                  rw [hmem u (List.Mem.head _), qc_mul_zero, ph_zero_smul, H.zero_add]
                  exact rih (fun u' hu' => hmem u' (List.Mem.tail _ hu'))
              exact hgen (gramSchmidt H rest) (orthRem H (gramSchmidt H rest) a) (orthRem_inner_mem hgs a)
            change H.add (orthRem H (gramSchmidt H rest) a)
              (H.neg (orthProj H (gramSchmidt H rest) (orthRem H (gramSchmidt H rest) a))) = _
            rw [h0, ph_neg_zero, ph_add_zero]
          rw [hr_rem] at hsub
          have hcancel := ph_add_cancel_left H (x := orthRem H (gramSchmidt H rest) a)
            (y := H.zero) (z := orthRem H (gramSchmidt H rest) (orthProj H (gramSchmidt H rest) a))
          rw [ph_add_zero, H.add_comm] at hcancel
          exact (hcancel hsub).symm
        conv => lhs; arg 3; rw [hsplit]
        rw [orthRem_add, orthRem_cons_eq_zero_of_tail horth hproj0,
            orthRem_head_eq_zero hr horth, H.zero_add]
      | tail _ hm =>
        exact orthRem_cons_eq_zero_of_tail horth (ih v hm)

private theorem orthRem_linComb_eq_zero {H : PreHilbert} {gs : List H.Carrier}
    {vs : List H.Carrier} (hvs : ∀ v ∈ vs, orthRem H gs v = H.zero)
    (cs : List QComplex) :
    orthRem H gs (LinCombH H (cs.zip vs)) = H.zero := by
  induction cs generalizing vs with
  | nil => exact orthRem_zero H gs
  | cons c crest ih =>
    cases vs with
    | nil => exact orthRem_zero H gs
    | cons v vrest =>
      change orthRem H gs (H.add (H.smul c v) (LinCombH H (crest.zip vrest))) = H.zero
      rw [orthRem_add, orthRem_smul, hvs v (List.Mem.head _), ph_smul_zero,
          ih (fun w hw => hvs w (List.Mem.tail _ hw)), H.zero_add]

private theorem orthRem_finiteRankSum_eq_zero {H : PreHilbert} {gs : List H.Carrier}
    (pairs : List (H.Carrier × H.Carrier))
    (hp : ∀ p ∈ pairs, orthRem H gs p.1 = H.zero) (z : H.Carrier) :
    orthRem H gs (FiniteRankSum H pairs z) = H.zero := by
  induction pairs with
  | nil => exact orthRem_zero H gs
  | cons p rest ih =>
    change orthRem H gs (H.add (H.smul (H.inner p.2 z) p.1) (FiniteRankSum H rest z)) = H.zero
    rw [orthRem_add, orthRem_smul, hp p (List.Mem.head _), ph_smul_zero,
        ih (fun q hq => hp q (List.Mem.tail _ hq)), H.zero_add]

private theorem exists_orthog_basis_of_finSpan {H : PreHilbert} (hf : HasFinSpan H) :
    ∃ gs : List H.Carrier, IsOrthogList H gs ∧ ∀ x : H.Carrier, orthRem H gs x = H.zero := by
  obtain ⟨basis, hbasis⟩ := hf
  refine ⟨gramSchmidt H basis, gramSchmidt_isOrthog H basis, fun x => ?_⟩
  obtain ⟨cs, _, hx⟩ := hbasis x
  rw [hx]
  exact orthRem_linComb_eq_zero (gramSchmidt_spans_mem H basis) cs

private def takeInfOrthog {α : Type} (e : Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => e n :: takeInfOrthog e n

private theorem takeInfOrthog_length {α : Type} (e : Nat → α) (n : Nat) :
    (takeInfOrthog e n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (takeInfOrthog e k).length + 1 = k + 1
    rw [ih]

private theorem takeInfOrthog_mem {α : Type} (e : Nat → α) (n : Nat) {x : α}
    (hx : x ∈ takeInfOrthog e n) : ∃ k, k < n ∧ e k = x := by
  induction n with
  | zero => cases hx
  | succ m ih =>
    cases hx with
    | head => exact ⟨m, Nat.lt_succ_self m, rfl⟩
    | tail _ hm =>
      obtain ⟨k, hkm, hk⟩ := ih hm
      exact ⟨k, Nat.lt_trans hkm (Nat.lt_succ_self m), hk⟩

private theorem takeInfOrthog_isOrthog {H : PreHilbert} {e : Nat → H.Carrier}
    (hpos : ∀ n, QRat.lt QRat.zero (H.inner (e n) (e n)).re)
    (horth : ∀ m n, m ≠ n → H.inner (e m) (e n) = QComplex.zero) (n : Nat) :
    IsOrthogList H (takeInfOrthog e n) := by
  induction n with
  | zero => trivial
  | succ k ih =>
    refine ⟨hpos k, ?_, ih⟩
    intro v hv
    obtain ⟨j, hjk, rfl⟩ := takeInfOrthog_mem e k hv
    exact horth k j (Nat.ne_of_gt hjk)

/-- Part (4c): No PreHilbert space has both a finite spanning set and an infinite orthogonal family. -/
private theorem not_finSpan_and_infOrthog (H : PreHilbert) :
    ¬ (HasFinSpan H ∧ HasInfOrthog H) := by
  rintro ⟨hfin, ⟨e, hpos, horth⟩⟩
  obtain ⟨gs, hgs, hspan⟩ := exists_orthog_basis_of_finSpan hfin
  let vs := takeInfOrthog e (gs.length + 1)
  have hvs : IsOrthogList H vs := takeInfOrthog_isOrthog hpos horth (gs.length + 1)
  have hle := orthog_length_le_of_spans hgs hvs (fun v _ => hspan v)
  rw [takeInfOrthog_length] at hle
  omega

/-- No infinite orthogonal PreHilbert space has compact negative identity. -/
private theorem not_compact_neg_id_of_infOrthog {H : PreHilbert} (hi : HasInfOrthog H) :
    ¬ IsCompactH H (fun x => H.neg x) := by
  intro hcomp
  obtain ⟨e, hpos, horth⟩ := hi
  obtain ⟨pairs, hpairs⟩ := hcomp qratHalf qrat_half_pos
  let us := pairs.map Prod.fst
  let gs := gramSchmidt H us
  have hgs : IsOrthogList H gs := gramSchmidt_isOrthog H us
  let N := 2 * gs.length + 1
  let vs := takeInfOrthog e N
  have hvs : IsOrthogList H vs := takeInfOrthog_isOrthog hpos horth N
  have hv_bound : ∀ v ∈ vs, QRat.le qratHalf (normBesselSum H gs v) := by
    intro v hv
    have hv_pos : QRat.lt QRat.zero (H.inner v v).re := isOrthogList_pos hvs v hv
    have happrox := hpairs v
    dsimp only at happrox
    let w := H.add (H.neg (orthProj H gs v)) (H.neg (FiniteRankSum H pairs v))
    let r := H.neg (orthRem H gs v)
    have hsplit : H.add (H.neg v) (H.neg (FiniteRankSum H pairs v)) = H.add w r := by
      have hv_eq : v = H.add (orthProj H gs v) (orthRem H gs v) := by
        unfold orthRem
        rw [H.add_comm (orthProj H gs v), H.add_assoc, ph_neg_add, ph_add_zero]
      have hneg_v : H.neg v = H.add (H.neg (orthProj H gs v)) (H.neg (orthRem H gs v)) := by
        conv => lhs; rw [hv_eq]
        rw [ph_neg_eq_smul, H.smul_add, ← ph_neg_eq_smul, ← ph_neg_eq_smul]
      rw [hneg_v]
      unfold w r
      rw [H.add_assoc, H.add_comm (H.neg (orthRem H gs v)), ← H.add_assoc]
    have hfr_span : orthRem H gs (FiniteRankSum H pairs v) = H.zero :=
      orthRem_finiteRankSum_eq_zero pairs (fun p hp =>
        gramSchmidt_spans_mem H us p.1 (List.mem_map_of_mem (f := Prod.fst) hp)) v
    have hfr_eq : FiniteRankSum H pairs v = orthProj H gs (FiniteRankSum H pairs v) := by
      have h1 : H.add (orthRem H gs (FiniteRankSum H pairs v))
          (orthProj H gs (FiniteRankSum H pairs v)) = FiniteRankSum H pairs v := by
        unfold orthRem
        rw [H.add_assoc, ph_neg_add, ph_add_zero]
      rw [hfr_span, H.zero_add] at h1
      exact h1.symm
    have hwr : H.inner w r = QComplex.zero := by
      unfold w r
      rw [ph_inner_add_left, ph_inner_neg_left, ph_inner_neg_left,
          ph_inner_neg_right, ph_inner_neg_right, qc_neg_neg, qc_neg_neg,
          orthProj_inner_orthRem hgs v, qc_zero_add]
      rw [hfr_eq]
      have hgen : ∀ (ls : List H.Carrier), (∀ u ∈ ls, H.inner u (orthRem H gs v) = QComplex.zero) →
          H.inner (orthProj H ls (FiniteRankSum H pairs v)) (orthRem H gs v) = QComplex.zero := by
        intro ls hls
        induction ls with
        | nil => exact ph_inner_zero_left H _
        | cons u rest ih =>
          change H.inner (H.add (H.smul _ u) (orthProj H rest _)) _ = QComplex.zero
          rw [ph_inner_add_left, ph_inner_smul_left, hls u (List.Mem.head _), qc_mul_zero,
              ih (fun u' hu' => hls u' (List.Mem.tail _ hu')), qc_add_zero]
      exact hgen gs (orthRem_inner_mem hgs v)
    have hrw : H.inner r w = QComplex.zero := by
      rw [← H.inner_conj, hwr]
      exact qc_ext rfl qrat_neg_zero
    have hpyth : (H.inner (H.add w r) (H.add w r)).re =
        QRat.add (H.inner w w).re (H.inner r r).re := by
      rw [ph_inner_add_left, H.inner_add_right w w r, H.inner_add_right r w r, hwr, hrw,
          qc_add_zero, qc_zero_add]
      rfl
    have hr_norm : (H.inner r r).re = (H.inner (orthRem H gs v) (orthRem H gs v)).re := by
      unfold r
      rw [ph_inner_neg_left, ph_inner_neg_right, qc_neg_neg]
    rw [hsplit, hpyth, hr_norm] at happrox
    have hrem_le : QRat.le (H.inner (orthRem H gs v) (orthRem H gs v)).re
        (QRat.mul qratHalf (H.inner v v).re) := by
      have h0 := qrat_add_le_add (H.inner_self_nonneg w)
        (qrat_le_refl (H.inner (orthRem H gs v) (orthRem H gs v)).re)
      rw [qrat_zero_add] at h0
      exact qrat_le_trans h0 happrox
    have hpyth_v := pythagoras_orthProj hgs v
    have h1 : QRat.le (H.inner v v).re
        (QRat.add (besselSum H gs v) (QRat.mul qratHalf (H.inner v v).re)) := by
      have h1' := qrat_add_le_add_left (besselSum H gs v) hrem_le
      rw [← hpyth_v] at h1'
      exact h1'
    have h2 : QRat.le (QRat.mul qratHalf (H.inner v v).re) (besselSum H gs v) := by
      have hsub := qrat_add_le_add_left (QRat.neg (QRat.mul qratHalf (H.inner v v).re)) h1
      have hlhs : QRat.add (QRat.neg (QRat.mul qratHalf (H.inner v v).re)) (H.inner v v).re =
          QRat.mul qratHalf (H.inner v v).re := by
        have hhalf2 : QRat.add qratHalf qratHalf = QRat.one := by
          unfold qratHalf
          apply qrat_mk_eq
          decide
        conv => lhs; rhs; rw [← qrat_one_mul (H.inner v v).re, ← hhalf2, qrat_right_distrib]
        rw [← qrat_add_assoc, qrat_neg_add, qrat_zero_add]
      have hrhs : QRat.add (QRat.neg (QRat.mul qratHalf (H.inner v v).re))
          (QRat.add (besselSum H gs v) (QRat.mul qratHalf (H.inner v v).re)) =
          besselSum H gs v := by
        rw [qrat_add_comm (besselSum H gs v), ← qrat_add_assoc, qrat_neg_add, qrat_zero_add]
      rw [hlhs, hrhs] at hsub
      exact hsub
    have h3 := qrat_mul_le_mul_of_nonneg_left (qrat_inv_pos hv_pos).1 h2
    rw [← qrat_mul_assoc, qrat_mul_comm (qratInv (H.inner v v).re) qratHalf,
        qrat_mul_assoc, qrat_inv_mul (fun h0 => hv_pos.2 h0.symm), qrat_mul_one] at h3
    exact h3
  have hlower : QRat.le (QRat.mul qratHalf (qratOfNat N)) (doubleNormBessel H gs vs) := by
    unfold doubleNormBessel
    rw [← takeInfOrthog_length e N, ← qratListSum_map_const qratHalf vs]
    exact qratListSum_le_of_pointwise _ _ vs hv_bound
  have hupper : QRat.le (doubleNormBessel H gs vs) (qratOfNat gs.length) :=
    doubleNormBessel_le_len hgs hvs
  have hcontra := qrat_le_trans hlower hupper
  unfold N at hcontra
  rw [qrat_mul_half_two_add_one] at hcontra
  exact qrat_not_add_half_le gs.length hcontra

/-- Lift a list of elements through a surjection (constructive, no Classical.choice). -/
private theorem lift_list_surj {α β : Type} (f : α → β) (hf : ∀ y, ∃ x, f x = y) :
    ∀ ys : List β, ∃ xs : List α, xs.map f = ys
  | [] => ⟨[], rfl⟩
  | y :: rest => by
    obtain ⟨x, hx⟩ := hf y
    obtain ⟨xs, hxs⟩ := lift_list_surj f hf rest
    exact ⟨x :: xs, by simp only [List.map, hx, hxs]⟩

private def linCombB (B : CStarAlg) : List (QComplex × B.Carrier) → B.Carrier
  | [] => B.zero
  | (c, b) :: rest => B.add (B.smul c b) (linCombB B rest)

private theorem gnsMod_smulB_eq_of_alg_eq {B : CStarAlg} (E : HilbertMod B) (τ : State B)
    {L2 : PreHilbert} {ι : B.Carrier → L2.Carrier} (hgns : IsGNSOfAlg B τ L2 ι)
    (x : E.Carrier) {a1 a2 : B.Carrier} (h : ι a1 = ι a2) :
    gnsModMk E τ (E.smulB x a1) = gnsModMk E τ (E.smulB x a2) := by
  apply Quotient.sound
  change (τ.eval (E.inner (E.add (E.smulB x a1) (E.neg (E.smulB x a2)))
    (E.add (E.smulB x a1) (E.neg (E.smulB x a2))))).re = QRat.zero
  have hdiff : E.add (E.smulB x a1) (E.neg (E.smulB x a2)) =
      E.smulB x (B.add a1 (B.neg a2)) := by
    rw [E.smulB_add_right, hm_smulB_neg_right]
  rw [hdiff]
  have hι0 : ι (B.add a1 (B.neg a2)) = L2.zero := by
    rw [hgns.2.1, cs_neg_eq_smul, hgns.2.2.1, ← ph_neg_eq_smul, h, L2.add_neg]
  have hτ0 : (τ.eval (B.mul (B.star (B.add a1 (B.neg a2))) (B.add a1 (B.neg a2)))).re =
      QRat.zero := by
    rw [← hgns.2.2.2, hι0, ph_inner_zero_left]; rfl
  obtain ⟨C, _, hC⟩ := B.pos_upper_bound (E.inner x x) (E.inner_pos x)
  have hconj := B.pos_conj _ (B.add a1 (B.neg a2)) hC
  rw [B.left_distrib (B.star (B.add a1 (B.neg a2))), B.right_distrib,
      B.smul_mul_right, B.smul_mul_left, B.mul_one, cs_mul_neg, cs_neg_mul] at hconj
  have heq : B.mul (B.mul (B.star (B.add a1 (B.neg a2))) (E.inner x x)) (B.add a1 (B.neg a2)) =
      E.inner (E.smulB x (B.add a1 (B.neg a2))) (E.smulB x (B.add a1 (B.neg a2))) := by
    rw [hm_inner_smulB_left, E.inner_smulB_right, B.mul_assoc]
  rw [heq] at hconj
  have hle := state_le_of_pos_sub τ hconj
  rw [τ.map_smul] at hle
  have hre : (QComplex.mul (QComplex.ofRat C)
      (τ.eval (B.mul (B.star (B.add a1 (B.neg a2))) (B.add a1 (B.neg a2))))).re = QRat.zero := by
    change QRat.add (QRat.mul C (τ.eval _).re) (QRat.neg (QRat.mul QRat.zero _)) = QRat.zero
    rw [hτ0, qrat_mul_zero, qrat_zero_mul, qrat_neg_zero, qrat_add_zero]
  rw [hre] at hle
  exact qrat_le_antisymm hle (state_inner_nonneg E τ _)

private theorem finiteRankSum_append (H : PreHilbert)
    (p1 p2 : List (H.Carrier × H.Carrier)) (z : H.Carrier) :
    FiniteRankSum H (p1 ++ p2) z = H.add (FiniteRankSum H p1 z) (FiniteRankSum H p2 z) := by
  induction p1 with
  | nil => exact (H.zero_add _).symm
  | cons p rest ih =>
    change H.add (H.smul (H.inner p.2 z) p.1) (FiniteRankSum H (rest ++ p2) z) =
      H.add (H.add (H.smul (H.inner p.2 z) p.1) (FiniteRankSum H rest z)) (FiniteRankSum H p2 z)
    rw [ih, H.add_assoc]

private def pushRankOnePairs {B : CStarAlg} (E : HilbertMod B) (τ : State B)
    (L2 : PreHilbert) (ι : B.Carrier → L2.Carrier) (bs : List B.Carrier)
    (x y : E.Carrier) : List ((gnsMod E τ).Carrier × (gnsMod E τ).Carrier) :=
  bs.map fun b =>
    ((gnsMod E τ).smul (QComplex.ofRat (qratInv (L2.inner (ι b) (ι b)).re))
      (gnsModMk E τ (E.smulB x b)),
     gnsModMk E τ (E.smulB y b))

private theorem push_rankOne_eq {B : CStarAlg} (E : HilbertMod B) (τ : State B)
    {L2 : PreHilbert} {ι : B.Carrier → L2.Carrier} (hgns : IsGNSOfAlg B τ L2 ι)
    {bs : List B.Carrier} (hspan : ∀ v : L2.Carrier, orthRem L2 (bs.map ι) v = L2.zero)
    (x y z : E.Carrier) :
    gnsModMk E τ (E.smulB x (E.inner y z)) =
      FiniteRankSum (gnsMod E τ) (pushRankOnePairs E τ L2 ι bs x y) (gnsModMk E τ z) := by
  let a := E.inner y z
  let pairsB : List (QComplex × B.Carrier) :=
    bs.map fun b => (QComplex.mul (QComplex.ofRat (qratInv (L2.inner (ι b) (ι b)).re))
      (L2.inner (ι b) (ι a)), b)
  let a' := linCombB B pairsB
  have hι_eq : ι a' = orthProj L2 (bs.map ι) (ι a) := by
    unfold a' pairsB
    clear hspan
    induction bs with
    | nil =>
      have h0 := hgns.2.2.1 QComplex.zero B.zero
      rw [cs_zero_smul, ph_zero_smul] at h0
      exact h0
    | cons b rest ih =>
      change ι (B.add (B.smul _ b) (linCombB B _)) = L2.add (L2.smul _ (ι b)) (orthProj L2 _ _)
      rw [hgns.2.1, hgns.2.2.1, ih]
  have ha_eq : ι a = ι a' := by
    rw [hι_eq]
    have h1 : L2.add (orthRem L2 (bs.map ι) (ι a)) (orthProj L2 (bs.map ι) (ι a)) = ι a := by
      unfold orthRem
      rw [L2.add_assoc, ph_neg_add, ph_add_zero]
    rw [hspan (ι a), L2.zero_add] at h1
    exact h1.symm
  rw [gnsMod_smulB_eq_of_alg_eq E τ hgns x ha_eq]
  unfold a' pairsB pushRankOnePairs
  clear hspan hι_eq ha_eq
  induction bs with
  | nil =>
    change gnsModMk E τ (E.smulB x B.zero) = gnsModMk E τ E.zero
    rw [hm_smulB_zero_right]
  | cons b rest ih =>
    change gnsModMk E τ (E.smulB x (B.add (B.smul _ b) (linCombB B _))) =
      (gnsMod E τ).add ((gnsMod E τ).smul _ _) (FiniteRankSum _ _ _)
    rw [E.smulB_add_right, E.smulB_smulC_right]
    change (gnsMod E τ).add ((gnsMod E τ).smul _ (gnsModMk E τ (E.smulB x b)))
      (gnsModMk E τ (E.smulB x (linCombB B _))) = _
    rw [ih]
    congr 1
    rw [← (gnsMod E τ).smul_mul_assoc]
    congr 1
    rw [qc_mul_comm (QComplex.ofRat _)]
    congr 1
    show L2.inner (ι b) (ι (E.inner y z)) = τ.eval (E.inner (E.smulB y b) z)
    rw [hgns.2.2.2, hm_inner_smulB_left]

private theorem push_finiteRankSumB {B : CStarAlg} (E : HilbertMod B) (τ : State B)
    {L2 : PreHilbert} {ι : B.Carrier → L2.Carrier} (hgns : IsGNSOfAlg B τ L2 ι)
    {bs : List B.Carrier} (hspan : ∀ v : L2.Carrier, orthRem L2 (bs.map ι) v = L2.zero)
    (pairs : List (E.Carrier × E.Carrier)) (z : E.Carrier) :
    gnsModMk E τ (FiniteRankSumB E pairs z) =
      FiniteRankSum (gnsMod E τ)
        (pairs.flatMap fun p => pushRankOnePairs E τ L2 ι bs p.1 p.2) (gnsModMk E τ z) := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    change gnsModMk E τ (E.add (E.smulB p.1 (E.inner p.2 z)) (FiniteRankSumB E rest z)) =
      FiniteRankSum (gnsMod E τ)
        (pushRankOnePairs E τ L2 ι bs p.1 p.2 ++
          rest.flatMap (fun q => pushRankOnePairs E τ L2 ι bs q.1 q.2))
        (gnsModMk E τ z)
    rw [finiteRankSum_append, ← push_rankOne_eq E τ hgns hspan p.1 p.2 z, ← ih]
    rfl

private theorem push_isCompactB {B : CStarAlg} (E : HilbertMod B) (τ : State B)
    {L2 : PreHilbert} {ι : B.Carrier → L2.Carrier} (hgns : IsGNSOfAlg B τ L2 ι)
    {bs : List B.Carrier} (hspan : ∀ v : L2.Carrier, orthRem L2 (bs.map ι) v = L2.zero)
    (T : E.Carrier → E.Carrier) (T' : (gnsMod E τ).Carrier → (gnsMod E τ).Carrier)
    (hT : ∀ x, T' (gnsModMk E τ x) = gnsModMk E τ (T x))
    (hc : IsCompactB E T) :
    IsCompactH (gnsMod E τ) T' := by
  intro eps heps
  obtain ⟨pairs, hpairs⟩ := hc eps heps
  refine ⟨pairs.flatMap (fun p => pushRankOnePairs E τ L2 ι bs p.1 p.2), fun z => ?_⟩
  refine Quotient.inductionOn (s := gnsModSetoid E τ) z fun x => ?_
  change ((gnsMod E τ).inner ((gnsMod E τ).add (T' (gnsModMk E τ x))
      ((gnsMod E τ).neg (FiniteRankSum (gnsMod E τ) _ (gnsModMk E τ x))))
      ((gnsMod E τ).add (T' (gnsModMk E τ x))
      ((gnsMod E τ).neg (FiniteRankSum (gnsMod E τ) _ (gnsModMk E τ x))))).re.le
    (QRat.mul eps ((gnsMod E τ).inner (gnsModMk E τ x) (gnsModMk E τ x)).re)
  rw [hT x, ← push_finiteRankSumB E τ hgns hspan pairs x]
  have hle := state_le_of_pos_sub τ (hpairs x)
  rw [τ.map_smul] at hle
  have hre : (QComplex.mul (QComplex.ofRat eps) (τ.eval (E.inner x x))).re =
      QRat.mul eps (τ.eval (E.inner x x)).re := by
    change QRat.add (QRat.mul eps (τ.eval (E.inner x x)).re)
      (QRat.neg (QRat.mul QRat.zero _)) = _
    rw [qrat_zero_mul, qrat_neg_zero, qrat_add_zero]
  rw [hre] at hle
  exact hle

/-- Construct the pushed-forward Fredholm module when L²(B, τ) has finite span. -/
private theorem gns_fredholm_of_finSpan {A B : CStarAlg} (τ : State B)
    {L2 : PreHilbert} {ι : B.Carrier → L2.Carrier} (hgns : IsGNSOfAlg B τ L2 ι)
    (hfin : HasFinSpan L2) (C : KasparovCycle A B) :
    ∃ (M : FredholmModule A) (Φ : C.mod.Carrier → M.space.Carrier),
      IsGNSPushforward C.mod τ M.space Φ ∧
      (∀ a x, (M.rep a).toFun (Φ x) = Φ ((C.rep a).toFun x)) ∧
      (∀ x, M.opF.toFun (Φ x) = Φ (C.opF.toFun x)) ∧
      (IsDegenerateCycle C → IsDegenerateFredholm M) := by
  obtain ⟨gs, _, hspan⟩ := exists_orthog_basis_of_finSpan hfin
  obtain ⟨bs, hbs⟩ := lift_list_surj ι hgns.1 gs
  rw [← hbs] at hspan
  let M : FredholmModule A := {
    space := gnsMod C.mod τ
    rep := fun a => pushOp C.mod τ (C.rep a)
    opF := pushOp C.mod τ C.opF
    rep_one := fun x => Quotient.inductionOn (s := gnsModSetoid C.mod τ) x fun a =>
      congrArg (gnsModMk C.mod τ) (C.rep_one a)
    rep_add := fun a b x => Quotient.inductionOn (s := gnsModSetoid C.mod τ) x fun u =>
      congrArg (gnsModMk C.mod τ) (C.rep_add a b u)
    rep_smul := fun c a x => Quotient.inductionOn (s := gnsModSetoid C.mod τ) x fun u =>
      congrArg (gnsModMk C.mod τ) (C.rep_smul c a u)
    rep_mul := fun a b x => Quotient.inductionOn (s := gnsModSetoid C.mod τ) x fun u =>
      congrArg (gnsModMk C.mod τ) (C.rep_mul a b u)
    rep_star := fun a x => Quotient.inductionOn (s := gnsModSetoid C.mod τ) x fun u =>
      congrArg (gnsModMk C.mod τ) (C.rep_star a u)
    rep_even := fun a x => Quotient.inductionOn (s := gnsModSetoid C.mod τ) x fun u =>
      congrArg (gnsModMk C.mod τ) (C.rep_even a u)
    opF_odd := fun x => Quotient.inductionOn (s := gnsModSetoid C.mod τ) x fun u =>
      congrArg (gnsModMk C.mod τ) (C.opF_odd u)
    comm_compact := fun a => push_isCompactB C.mod τ hgns hspan _ _ (fun _ => rfl) (C.comm_compact a)
    sq_compact := fun a => push_isCompactB C.mod τ hgns hspan _ _ (fun _ => rfl) (C.sq_compact a)
    sa_compact := fun a => push_isCompactB C.mod τ hgns hspan _ _ (fun _ => rfl) (C.sa_compact a)
  }
  refine ⟨M, gnsModMk C.mod τ, gnsMod_is_pushforward C.mod τ, fun _ _ => rfl, fun _ => rfl, ?_⟩
  rintro ⟨h1, h2, h3⟩
  refine ⟨fun a x => Quotient.inductionOn (s := gnsModSetoid C.mod τ) x fun u =>
      congrArg (gnsModMk C.mod τ) (h1 a u),
    fun a x => Quotient.inductionOn (s := gnsModSetoid C.mod τ) x fun u =>
      congrArg (gnsModMk C.mod τ) (h2 a u),
    fun a x => Quotient.inductionOn (s := gnsModSetoid C.mod τ) x fun u =>
      congrArg (gnsModMk C.mod τ) (h3 a u)⟩

/-- Part (4a): Finite-dimensional GNS space implies StatePushforwardValid. -/
private theorem state_pushforward_valid_of_finSpan {B : CStarAlg} {τ : State B}
    {L2 : PreHilbert} {ι : B.Carrier → L2.Carrier} (hgns : IsGNSOfAlg B τ L2 ι)
    (hfin : HasFinSpan L2) : StatePushforwardValid B τ := by
  intro A C
  obtain ⟨M, Φ, hp, hrep, hopF, _⟩ := gns_fredholm_of_finSpan τ hgns hfin C
  exact ⟨M, Φ, hp, hrep, hopF⟩


/-! ## Section 5: Parts (4b), (2), and (1) -/

private def qComplexAlg : CStarAlg where
  Carrier := QComplex
  zero := QComplex.zero
  one := QComplex.one
  add := QComplex.add
  neg := qcNeg
  smul := QComplex.mul
  mul := QComplex.mul
  star := QComplex.conj
  IsPos := fun z => z.im = QRat.zero ∧ QRat.le QRat.zero z.re
  normSq := qcNormSq
  add_assoc := qc_add_assoc
  add_comm := qc_add_comm
  zero_add := qc_zero_add
  add_neg := qc_add_neg
  mul_assoc := qc_mul_assoc
  one_mul := qc_one_mul
  mul_one := qc_mul_one
  left_distrib := qc_left_distrib
  right_distrib := qc_right_distrib
  smul_one := qc_one_mul
  smul_add := qc_left_distrib
  add_smul := qc_right_distrib
  smul_mul_assoc := qc_mul_assoc
  smul_mul_left := fun c a b => qc_mul_assoc c a b
  smul_mul_right := fun c a b => by rw [← qc_mul_assoc, qc_mul_comm a c, qc_mul_assoc]
  star_invol := qc_conj_conj
  star_add := qc_conj_add
  star_smul := qc_conj_mul
  star_mul := fun a b => by rw [qc_conj_mul, qc_mul_comm]
  star_one := qc_conj_ofRat QRat.one
  pos_star_mul := fun a => by
    rw [qc_mul_conj_self]
    exact ⟨rfl, qc_normSq_nonneg a⟩
  pos_add := fun a b ⟨hai, har⟩ ⟨hbi, hbr⟩ =>
    ⟨by change QRat.add a.im b.im = QRat.zero; rw [hai, hbi, qrat_add_zero],
     by have h := qrat_add_le_add har hbr; rw [qrat_add_zero] at h; exact h⟩
  pos_smul := fun r a hr ⟨hai, har⟩ =>
    ⟨by change QRat.add (QRat.mul r a.im) (QRat.mul QRat.zero a.re) = QRat.zero
        rw [hai, qrat_mul_zero, qrat_zero_mul, qrat_add_zero],
     by change QRat.le QRat.zero (QRat.add (QRat.mul r a.re) (QRat.neg (QRat.mul QRat.zero a.im)))
        rw [qrat_zero_mul, qrat_neg_zero, qrat_add_zero]
        exact qrat_mul_nonneg hr har⟩
  pos_conj := fun a b ⟨hai, har⟩ => by
    have heq : QComplex.mul (QComplex.mul (QComplex.conj b) a) b =
        QComplex.mul (QComplex.ofRat (qcNormSq b)) a := by
      rw [qc_mul_assoc, qc_mul_comm a b, ← qc_mul_assoc, qc_mul_conj_self]
    rw [heq]
    refine ⟨?_, ?_⟩
    · change QRat.add (QRat.mul (qcNormSq b) a.im) (QRat.mul QRat.zero a.re) = QRat.zero
      rw [hai, qrat_mul_zero, qrat_zero_mul, qrat_add_zero]
    · change QRat.le QRat.zero (QRat.add (QRat.mul (qcNormSq b) a.re) (QRat.neg (QRat.mul QRat.zero a.im)))
      rw [qrat_zero_mul, qrat_neg_zero, qrat_add_zero]
      exact qrat_mul_nonneg (qc_normSq_nonneg b) har
  normSq_nonneg := qc_normSq_nonneg
  normSq_zero_iff := fun a =>
    ⟨qc_normSq_eq_zero, fun h => by
      rw [h]; change QRat.add (QRat.mul QRat.zero QRat.zero) (QRat.mul QRat.zero QRat.zero) = QRat.zero
      rw [qrat_zero_mul, qrat_add_zero]⟩
  normSq_star := qc_normSq_conj
  normSq_mul_le := fun a b => by rw [qc_normSq_mul]; exact qrat_le_refl _
  normSq_cstar := fun a => by rw [qc_normSq_mul, qc_normSq_conj]
  star_mul_le_normSq := fun a => by
    rw [qc_mul_conj_self, qc_mul_one]
    refine ⟨?_, ?_⟩
    · change QRat.add QRat.zero (QRat.neg QRat.zero) = QRat.zero
      rw [qrat_neg_zero, qrat_add_zero]
    · change QRat.le QRat.zero (QRat.add (qcNormSq a) (QRat.neg (qcNormSq a)))
      rw [qrat_add_neg]; exact qrat_le_refl _
  pos_upper_bound := fun a ⟨hai, har⟩ => by
    refine ⟨a.re, har, ?_, ?_⟩
    · change QRat.add (QRat.add (QRat.mul a.re QRat.zero) (QRat.mul QRat.zero QRat.one)) (QRat.neg a.im) = QRat.zero
      rw [hai, qrat_mul_zero, qrat_zero_mul, qrat_neg_zero, qrat_add_zero, qrat_add_zero]
    · change QRat.le QRat.zero (QRat.add (QRat.add (QRat.mul a.re QRat.one) (QRat.neg (QRat.mul QRat.zero QRat.zero))) (QRat.neg a.re))
      rw [qrat_mul_one, qrat_zero_mul, qrat_neg_zero, qrat_add_zero, qrat_add_neg]
      exact qrat_le_refl _

private theorem cs_pos_zero (B : CStarAlg) : B.IsPos B.zero := by
  have h := B.pos_star_mul B.zero
  rw [cs_star_zero, cs_zero_mul] at h
  exact h

private theorem cs_neg_neg (B : CStarAlg) (a : B.Carrier) : B.neg (B.neg a) = a := by
  have h := cs_add_cancel_left B (a := B.neg a) (b := B.neg (B.neg a)) (c := a)
  rw [B.add_neg, cs_neg_add] at h
  exact h rfl

private def trivialCycle (B : CStarAlg) : KasparovCycle qComplexAlg B where
  mod := selfHilbertMod B
  rep := fun (c : QComplex) => {
    toFun := fun (b : B.Carrier) => B.smul c b
    adj := fun (b : B.Carrier) => B.smul (QComplex.conj c) b
    map_add := fun (x y : B.Carrier) => B.smul_add c x y
    map_smulC := fun (d : QComplex) (x : B.Carrier) => by
      change B.smul c (B.smul d x) = B.smul d (B.smul c x)
      rw [← B.smul_mul_assoc, qc_mul_comm c d, B.smul_mul_assoc]
    map_smulB := fun (x b : B.Carrier) => (B.smul_mul_left c x b).symm
    adj_spec := fun (x y : B.Carrier) => by
      change B.mul (B.star (B.smul c x)) y = B.mul (B.star x) (B.smul (QComplex.conj c) y)
      rw [B.star_smul, B.smul_mul_left, B.smul_mul_right]
    bounded := ⟨qcNormSq c, qc_normSq_nonneg c, fun (x : B.Carrier) => by
      change B.IsPos (B.add (B.smul (QComplex.ofRat (qcNormSq c)) (B.mul (B.star x) x))
        (B.neg (B.mul (B.star (B.smul c x)) (B.smul c x))))
      rw [B.star_smul, B.smul_mul_left, B.smul_mul_right, ← B.smul_mul_assoc,
          qc_mul_conj_self, B.add_neg]
      exact cs_pos_zero B⟩
  }
  opF := {
    toFun := fun _ => B.zero
    adj := fun _ => B.zero
    map_add := fun _ _ => (B.zero_add B.zero).symm
    map_smulC := fun c _ => (cs_smul_zero B c).symm
    map_smulB := fun _ b => (cs_zero_mul B b).symm
    adj_spec := fun (x y : B.Carrier) => by
      change B.mul (B.star B.zero) y = B.mul (B.star x) B.zero
      rw [cs_star_zero, cs_zero_mul, cs_mul_zero]
    bounded := ⟨QRat.zero, qrat_le_refl QRat.zero, fun (x : B.Carrier) => by
      change B.IsPos (B.add (B.smul (QComplex.ofRat QRat.zero) (B.mul (B.star x) x))
        (B.neg (B.mul (B.star B.zero) B.zero)))
      rw [cs_star_zero, cs_zero_mul, cs_neg_eq_smul, cs_smul_zero, cs_add_zero]
      exact B.pos_smul QRat.zero _ (qrat_le_refl QRat.zero) (B.pos_star_mul x)⟩
  }
  rep_one := fun (x : B.Carrier) => B.smul_one x
  rep_add := fun (a b : QComplex) (x : B.Carrier) => B.add_smul a b x
  rep_smul := fun (c a : QComplex) (x : B.Carrier) => B.smul_mul_assoc c a x
  rep_mul := fun (a b : QComplex) (x : B.Carrier) => B.smul_mul_assoc a b x
  rep_star := fun _ _ => rfl
  rep_even := fun _ _ => rfl
  opF_odd := fun _ => by
    change B.zero = B.neg B.zero
    rw [cs_neg_eq_smul, cs_smul_zero]
  comm_compact := fun (c : QComplex) eps heps => ⟨[], fun (z : B.Carrier) => by
    change B.IsPos (B.add (B.smul (QComplex.ofRat eps) (B.mul (B.star z) z))
      (B.neg (B.mul (B.star (B.add (B.add (B.smul c B.zero) (B.neg B.zero)) (B.neg B.zero)))
        (B.add (B.add (B.smul c B.zero) (B.neg B.zero)) (B.neg B.zero)))))
    have hz : B.add (B.add (B.smul c B.zero) (B.neg B.zero)) (B.neg B.zero) = B.zero := by
      rw [cs_smul_zero, cs_neg_eq_smul, cs_smul_zero, B.zero_add, B.zero_add]
    rw [hz, cs_star_zero, cs_zero_mul, cs_neg_eq_smul, cs_smul_zero, cs_add_zero]
    exact B.pos_smul eps _ heps.1 (B.pos_star_mul z)⟩
  sq_compact := fun (c : QComplex) eps heps => ⟨[(B.smul (qcNeg c) B.one, B.one)], fun (z : B.Carrier) => by
    have hd : B.add (B.smul c (B.add B.zero (B.neg z)))
        (B.neg (B.add (B.mul (B.smul (qcNeg c) B.one) (B.mul (B.star B.one) z)) B.zero)) = B.zero := by
      rw [B.zero_add, cs_add_zero, B.star_one, B.one_mul, B.smul_mul_left, B.one_mul,
          cs_neg_eq_smul B z, ← B.smul_mul_assoc, qc_mul_neg, qc_mul_one, B.add_neg]
    change B.IsPos (B.add (B.smul (QComplex.ofRat eps) (B.mul (B.star z) z))
      (B.neg (B.mul (B.star (B.add (B.smul c (B.add B.zero (B.neg z)))
        (B.neg (B.add (B.mul (B.smul (qcNeg c) B.one) (B.mul (B.star B.one) z)) B.zero))))
        (B.add (B.smul c (B.add B.zero (B.neg z)))
        (B.neg (B.add (B.mul (B.smul (qcNeg c) B.one) (B.mul (B.star B.one) z)) B.zero))))))
    rw [hd, cs_star_zero, cs_zero_mul, cs_neg_eq_smul, cs_smul_zero, cs_add_zero]
    exact B.pos_smul eps _ heps.1 (B.pos_star_mul z)⟩
  sa_compact := fun (c : QComplex) eps heps => ⟨[], fun (z : B.Carrier) => by
    have hz : B.add (B.smul c (B.add B.zero (B.neg B.zero))) (B.neg B.zero) = B.zero := by
      rw [B.zero_add, cs_neg_eq_smul, cs_smul_zero, cs_smul_zero, B.zero_add]
    change B.IsPos (B.add (B.smul (QComplex.ofRat eps) (B.mul (B.star z) z))
      (B.neg (B.mul (B.star (B.add (B.smul c (B.add B.zero (B.neg B.zero))) (B.neg B.zero)))
        (B.add (B.smul c (B.add B.zero (B.neg B.zero))) (B.neg B.zero)))))
    rw [hz, cs_star_zero, cs_zero_mul, cs_neg_eq_smul, cs_smul_zero, cs_add_zero]
    exact B.pos_smul eps _ heps.1 (B.pos_star_mul z)⟩

/-- Part (4b): Infinite orthogonal family in L²(B, τ) refutes StatePushforwardValid B τ. -/
private theorem not_state_pushforward_valid_of_infOrthog {B : CStarAlg} {τ : State B}
    {L2 : PreHilbert} {ι : B.Carrier → L2.Carrier} (hgns : IsGNSOfAlg B τ L2 ι)
    (hi : HasInfOrthog L2) : ¬ StatePushforwardValid B τ := by
  intro hvalid
  obtain ⟨M, Φ, hpush, _, hopF⟩ := hvalid qComplexAlg (trivialCycle B)
  have hcomp_sq := M.sq_compact qComplexAlg.one
  have hΦ0 : Φ (trivialCycle B).mod.zero = M.space.zero := by
    have h := hpush.2.2.1 QComplex.zero (trivialCycle B).mod.zero
    rw [hm_zero_smulC, ph_zero_smul] at h
    exact h
  have hopF0 : ∀ h : M.space.Carrier, M.opF.toFun h = M.space.zero := by
    intro h
    obtain ⟨b, rfl⟩ := hpush.1 h
    rw [hopF b]
    exact hΦ0
  have hneg_comp : IsCompactH M.space (fun x => M.space.neg x) := by
    intro eps heps
    obtain ⟨pairs, hpairs⟩ := hcomp_sq eps heps
    refine ⟨pairs, fun z => ?_⟩
    have h := hpairs z
    dsimp only at h ⊢
    rw [M.rep_one, hopF0, M.space.zero_add] at h
    exact h
  obtain ⟨e, hpos, horth⟩ := hi
  have hinfM : HasInfOrthog M.space := by
    let b : Nat → B.Carrier := fun n => Classical.choose (hgns.1 (e n))
    have hb : ∀ n, ι (b n) = e n := fun n => Classical.choose_spec (hgns.1 (e n))
    refine ⟨fun n => Φ (b n), ?_, ?_⟩
    · intro n
      have h1 : M.space.inner (Φ (b n)) (Φ (b n)) = τ.eval (B.mul (B.star (b n)) (b n)) :=
        hpush.2.2.2.2 (b n) (b n)
      have h2 : L2.inner (e n) (e n) = τ.eval (B.mul (B.star (b n)) (b n)) := by
        rw [← hb n, hgns.2.2.2]
      rw [h1, ← h2]; exact hpos n
    · intro m n hmn
      have h1 : M.space.inner (Φ (b m)) (Φ (b n)) = τ.eval (B.mul (B.star (b m)) (b n)) :=
        hpush.2.2.2.2 (b m) (b n)
      have h2 : L2.inner (e m) (e n) = τ.eval (B.mul (B.star (b m)) (b n)) := by
        rw [← hb m, ← hb n, hgns.2.2.2]
      rw [h1, ← h2]; exact horth m n hmn
  exact not_compact_neg_id_of_infOrthog hinfM hneg_comp

/-- Part (2): Character pushforward maps rank-1 B-compact operators to rank-1 operators. -/
private theorem character_gns_finSpan (B : CStarAlg) (χ : Character B) :
    HasFinSpan (gnsAlg B χ.toState) := by
  refine ⟨[gnsAlgMk B χ.toState B.one], fun h => ?_⟩
  refine Quotient.inductionOn (s := gnsModSetoid (selfHilbertMod B) χ.toState) h fun (b : B.Carrier) => ?_
  refine ⟨[χ.eval b], rfl, ?_⟩
  change gnsAlgMk B χ.toState b =
    (gnsAlg B χ.toState).add ((gnsAlg B χ.toState).smul (χ.eval b) (gnsAlgMk B χ.toState B.one))
      (gnsAlg B χ.toState).zero
  rw [ph_add_zero]
  apply Quotient.sound
  change (χ.eval (B.mul (B.star (B.add b (B.neg (B.smul (χ.eval b) B.one))))
    (B.add b (B.neg (B.smul (χ.eval b) B.one))))).re = QRat.zero
  rw [χ.map_mul, χ.map_star]
  have h0 : χ.eval (B.add b (B.neg (B.smul (χ.eval b) B.one))) = QComplex.zero := by
    rw [χ.map_add, cs_neg_eq_smul, χ.map_smul, χ.map_smul, χ.map_one, qc_mul_one,
        qc_neg_mul, qc_one_mul, qc_add_neg]
  rw [h0, qc_mul_zero]; rfl

private theorem part2_character_pushforward (A B : CStarAlg) (χ : Character B)
    (C : KasparovCycle A B) :
    ∃ (M : FredholmModule A) (Φ : C.mod.Carrier → M.space.Carrier),
      IsGNSPushforward C.mod χ.toState M.space Φ ∧
      (∀ a x, (M.rep a).toFun (Φ x) = Φ ((C.rep a).toFun x)) ∧
      (∀ x, M.opF.toFun (Φ x) = Φ (C.opF.toFun x)) ∧
      (∀ x y z, Φ (C.mod.smulB x (C.mod.inner y z)) =
        M.space.smul (M.space.inner (Φ y) (Φ z)) (Φ x)) := by
  obtain ⟨M, Φ, hpush, hrep, hopF, _⟩ :=
    gns_fredholm_of_finSpan χ.toState (gnsAlg_is_gns B χ.toState) (character_gns_finSpan B χ) C
  refine ⟨M, Φ, hpush, hrep, hopF, fun x y z => ?_⟩
  let c := M.space.inner (Φ y) (Φ z)
  have hc : c = χ.eval (C.mod.inner y z) := hpush.2.2.2.2 y z
  let d := M.space.add (Φ (C.mod.smulB x (C.mod.inner y z))) (M.space.neg (M.space.smul c (Φ x)))
  have hd : d = Φ (C.mod.add (C.mod.smulB x (C.mod.inner y z)) (C.mod.neg (C.mod.smulC c x))) := by
    unfold d
    rw [hpush.2.1, hm_neg_eq_smulC, hpush.2.2.1, hpush.2.2.1, ← ph_neg_eq_smul]
  have hd0 : (M.space.inner d d).re = QRat.zero := by
    rw [hd, hpush.2.2.2.2]
    let b := C.mod.inner y z
    have hinner : C.mod.inner (C.mod.add (C.mod.smulB x b) (C.mod.neg (C.mod.smulC c x)))
        (C.mod.add (C.mod.smulB x b) (C.mod.neg (C.mod.smulC c x))) =
        B.add (B.add (B.mul (B.star b) (B.mul (C.mod.inner x x) b))
          (B.neg (B.smul c (B.mul (B.star b) (C.mod.inner x x)))))
        (B.add (B.neg (B.smul (QComplex.conj c) (B.mul (C.mod.inner x x) b)))
          (B.smul (QComplex.mul (QComplex.conj c) c) (C.mod.inner x x))) := by
      rw [hm_inner_add_left, C.mod.inner_add_right, C.mod.inner_add_right,
          hm_inner_smulB_left, C.mod.inner_smulB_right,
          hm_inner_neg_right, C.mod.inner_smulC_right, hm_inner_smulB_left,
          hm_inner_neg_left, hm_inner_smulC_left, C.mod.inner_smulB_right,
          hm_inner_neg_left, hm_inner_neg_right, cs_neg_neg,
          hm_inner_smulC_left, C.mod.inner_smulC_right, ← B.smul_mul_assoc]
    rw [hinner]
    have heval : χ.eval (B.add (B.add (B.mul (B.star b) (B.mul (C.mod.inner x x) b))
          (B.neg (B.smul c (B.mul (B.star b) (C.mod.inner x x)))))
        (B.add (B.neg (B.smul (QComplex.conj c) (B.mul (C.mod.inner x x) b)))
          (B.smul (QComplex.mul (QComplex.conj c) c) (C.mod.inner x x)))) = QComplex.zero := by
      rw [χ.map_add, χ.map_add, χ.map_add,
          cs_neg_eq_smul, cs_neg_eq_smul, χ.map_smul, χ.map_smul, χ.map_smul, χ.map_smul, χ.map_smul,
          χ.map_mul, χ.map_mul, χ.map_mul, χ.map_star,
          ← hc, qc_neg_mul, qc_one_mul, qc_neg_mul, qc_one_mul]
      let p := QComplex.mul (QComplex.conj c) (QComplex.mul c (χ.eval (C.mod.inner x x)))
      have h1 : QComplex.mul (QComplex.conj c) (QComplex.mul (χ.eval (C.mod.inner x x)) c) = p := by
        unfold p; rw [qc_mul_comm (χ.eval (C.mod.inner x x)) c]
      have h2 : QComplex.mul c (QComplex.mul (QComplex.conj c) (χ.eval (C.mod.inner x x))) = p := by
        unfold p; rw [← qc_mul_assoc, qc_mul_comm c (QComplex.conj c), qc_mul_assoc]
      have h3 : QComplex.mul (QComplex.mul (QComplex.conj c) c) (χ.eval (C.mod.inner x x)) = p := by
        unfold p; rw [qc_mul_assoc]
      rw [h1, h2, h3, qc_add_neg, qc_neg_add, qc_add_zero]
    rw [heval]; rfl
  have hd_zero := M.space.inner_self_eq_zero d hd0
  have h1 : M.space.add d (M.space.smul c (Φ x)) = Φ (C.mod.smulB x (C.mod.inner y z)) := by
    unfold d
    rw [M.space.add_assoc, ph_neg_add, ph_add_zero]
  rw [hd_zero, M.space.zero_add] at h1
  exact h1.symm

/-! ### Part (1): Cyclic Decomposition of FinDimRep and Weighted Direct Sum of Fredholm Modules -/

private structure CyclicComp (B : CStarAlg) (V : PreHilbert) (π : StarRep B V) where
  gen : V.Carrier
  gen_pos : QRat.lt QRat.zero (V.inner gen gen).re
  basis : List B.Carrier
  basis_orthog : IsOrthogList V (basis.map fun b => (π.act b).toFun gen)
  basis_spans : ∀ a : B.Carrier,
    orthRem V (basis.map fun b => (π.act b).toFun gen) ((π.act a).toFun gen) = V.zero

private def cycVecs {B : CStarAlg} {V : PreHilbert} {π : StarRep B V}
    (c : CyclicComp B V π) : List V.Carrier :=
  c.basis.map fun b => (π.act b).toFun c.gen

private theorem starRep_act_zero {B : CStarAlg} {V : PreHilbert} (π : StarRep B V) (v : V.Carrier) :
    (π.act B.zero).toFun v = V.zero := by
  have h := π.act_smul QComplex.zero B.zero v
  rw [cs_zero_smul, ph_zero_smul] at h
  exact h

private theorem starRep_act_neg {B : CStarAlg} {V : PreHilbert} (π : StarRep B V)
    (a : B.Carrier) (v : V.Carrier) :
    (π.act (B.neg a)).toFun v = V.neg ((π.act a).toFun v) := by
  rw [cs_neg_eq_smul, π.act_smul, ← ph_neg_eq_smul]

private def projCoeffB {B : CStarAlg} {V : PreHilbert} (π : StarRep B V)
    (w : V.Carrier) (bs : List B.Carrier) (v : V.Carrier) : B.Carrier :=
  linCombB B (bs.map fun b =>
    (QComplex.mul (QComplex.ofRat (qratInv (V.inner ((π.act b).toFun w) ((π.act b).toFun w)).re))
      (V.inner ((π.act b).toFun w) v), b))

private theorem starRep_projCoeffB {B : CStarAlg} {V : PreHilbert} (π : StarRep B V)
    (w : V.Carrier) (bs : List B.Carrier) (v : V.Carrier) :
    (π.act (projCoeffB π w bs v)).toFun w =
      orthProj V (bs.map fun b => (π.act b).toFun w) v := by
  unfold projCoeffB
  induction bs with
  | nil => exact starRep_act_zero π w
  | cons b rest ih =>
    change (π.act (B.add (B.smul _ b) (linCombB B _))).toFun w =
      V.add (V.smul _ ((π.act b).toFun w)) (orthProj V _ v)
    rw [π.act_add, π.act_smul, ih]

private theorem projCoeffB_add {B : CStarAlg} {V : PreHilbert} (π : StarRep B V)
    (w : V.Carrier) (bs : List B.Carrier) (v1 v2 : V.Carrier) :
    projCoeffB π w bs (V.add v1 v2) = B.add (projCoeffB π w bs v1) (projCoeffB π w bs v2) := by
  unfold projCoeffB
  induction bs with
  | nil => exact (B.zero_add B.zero).symm
  | cons b rest ih =>
    change B.add (B.smul _ b) (linCombB B _) =
      B.add (B.add (B.smul _ b) (linCombB B _)) (B.add (B.smul _ b) (linCombB B _))
    rw [V.inner_add_right, qc_left_distrib, B.add_smul, ih]
    let x := B.smul (QComplex.mul (QComplex.ofRat (qratInv (V.inner ((π.act b).toFun w) ((π.act b).toFun w)).re))
      (V.inner ((π.act b).toFun w) v1)) b
    let y := B.smul (QComplex.mul (QComplex.ofRat (qratInv (V.inner ((π.act b).toFun w) ((π.act b).toFun w)).re))
      (V.inner ((π.act b).toFun w) v2)) b
    let r1 := linCombB B (rest.map fun b =>
      (QComplex.mul (QComplex.ofRat (qratInv (V.inner ((π.act b).toFun w) ((π.act b).toFun w)).re))
        (V.inner ((π.act b).toFun w) v1), b))
    let r2 := linCombB B (rest.map fun b =>
      (QComplex.mul (QComplex.ofRat (qratInv (V.inner ((π.act b).toFun w) ((π.act b).toFun w)).re))
        (V.inner ((π.act b).toFun w) v2), b))
    change B.add (B.add x y) (B.add r1 r2) = B.add (B.add x r1) (B.add y r2)
    rw [B.add_assoc, ← B.add_assoc y, B.add_comm y r1, B.add_assoc, B.add_assoc]

private theorem projCoeffB_smul {B : CStarAlg} {V : PreHilbert} (π : StarRep B V)
    (w : V.Carrier) (bs : List B.Carrier) (c : QComplex) (v : V.Carrier) :
    projCoeffB π w bs (V.smul c v) = B.smul c (projCoeffB π w bs v) := by
  unfold projCoeffB
  induction bs with
  | nil => exact (cs_smul_zero B c).symm
  | cons b rest ih =>
    change B.add (B.smul _ b) (linCombB B _) = B.smul c (B.add (B.smul _ b) (linCombB B _))
    rw [V.inner_smul_right, ← qc_mul_assoc, qc_mul_comm (QComplex.ofRat _) c,
        qc_mul_assoc, B.smul_mul_assoc, B.smul_add, ih]

private theorem build_cyclic_aux {B : CStarAlg} {V : PreHilbert} (π : StarRep B V)
    {gs_all : List V.Carrier} (hgs_all : IsOrthogList V gs_all)
    (hspan_all : ∀ v : V.Carrier, orthRem V gs_all v = V.zero)
    (w : V.Carrier) (hw : QRat.lt QRat.zero (V.inner w w).re) :
    ∀ (fuel : Nat) (bs : List B.Carrier),
      IsOrthogList V (bs.map fun b => (π.act b).toFun w) →
      gs_all.length - bs.length ≤ fuel →
      ∃ bs' : List B.Carrier,
        IsOrthogList V (bs'.map fun b => (π.act b).toFun w) ∧
        ∀ a : B.Carrier, orthRem V (bs'.map fun b => (π.act b).toFun w) ((π.act a).toFun w) = V.zero
  | 0, bs, hbs, hfuel => by
    have hlen_le : bs.length ≤ gs_all.length := by
      have h := orthog_length_le_of_spans hgs_all hbs (fun v _ => hspan_all v)
      rw [List.length_map] at h
      exact h
    have hlen_eq : bs.length = gs_all.length := by omega
    refine ⟨bs, hbs, fun a => ?_⟩
    cases Classical.em ((V.inner (orthRem V (bs.map fun b => (π.act b).toFun w) ((π.act a).toFun w))
        (orthRem V (bs.map fun b => (π.act b).toFun w) ((π.act a).toFun w))).re = QRat.zero) with
    | inl hr => exact V.inner_self_eq_zero _ hr
    | inr hr =>
      exfalso
      let us := bs.map fun b => (π.act b).toFun w
      let r := orthRem V us ((π.act a).toFun w)
      have hr_pos : QRat.lt QRat.zero (V.inner r r).re := ⟨V.inner_self_nonneg r, fun h0 => hr h0.symm⟩
      have horth : IsOrthogList V (r :: us) := ⟨hr_pos, fun u hu => by
        rw [← V.inner_conj, orthRem_inner_mem hbs ((π.act a).toFun w) u hu]
        exact qc_ext rfl qrat_neg_zero, hbs⟩
      have hle := orthog_length_le_of_spans hgs_all horth (fun v _ => hspan_all v)
      change us.length + 1 ≤ gs_all.length at hle
      have hus : us.length = bs.length := List.length_map _
      omega
  | fuel + 1, bs, hbs, hfuel => by
    cases Classical.em (∀ a : B.Carrier,
        orthRem V (bs.map fun b => (π.act b).toFun w) ((π.act a).toFun w) = V.zero) with
    | inl hall => exact ⟨bs, hbs, hall⟩
    | inr hall =>
      have hex : ∃ a : B.Carrier,
          orthRem V (bs.map fun b => (π.act b).toFun w) ((π.act a).toFun w) ≠ V.zero :=
        Classical.byContradiction fun hno => hall fun a =>
          Classical.byContradiction fun hne => hno ⟨a, hne⟩
      obtain ⟨a, ha⟩ := hex
      let us := bs.map fun b => (π.act b).toFun w
      let a' := B.add a (B.neg (projCoeffB π w bs ((π.act a).toFun w)))
      have ha'_eq : (π.act a').toFun w = orthRem V us ((π.act a).toFun w) := by
        unfold a' orthRem us
        rw [π.act_add, starRep_act_neg, starRep_projCoeffB]
      have hr_pos : QRat.lt QRat.zero (V.inner ((π.act a').toFun w) ((π.act a').toFun w)).re := by
        refine ⟨V.inner_self_nonneg _, fun h0 => ha ?_⟩
        rw [← ha'_eq]
        exact V.inner_self_eq_zero _ h0.symm
      have hbs' : IsOrthogList V ((a' :: bs).map fun b => (π.act b).toFun w) := by
        refine ⟨hr_pos, fun u hu => ?_, hbs⟩
        dsimp only
        rw [ha'_eq, ← V.inner_conj, orthRem_inner_mem hbs ((π.act a).toFun w) u hu]
        exact qc_ext rfl qrat_neg_zero
      have hlen_le : (a' :: bs).length ≤ gs_all.length := by
        have h := orthog_length_le_of_spans hgs_all hbs' (fun v _ => hspan_all v)
        rw [List.length_map] at h
        exact h
      exact build_cyclic_aux π hgs_all hspan_all w hw fuel (a' :: bs) hbs' (by
        change gs_all.length - (bs.length + 1) ≤ fuel
        change bs.length + 1 ≤ gs_all.length at hlen_le
        omega)

private theorem exists_cyclic_comp {B : CStarAlg} {V : PreHilbert} (π : StarRep B V)
    {gs_all : List V.Carrier} (hgs_all : IsOrthogList V gs_all)
    (hspan_all : ∀ v : V.Carrier, orthRem V gs_all v = V.zero)
    (w : V.Carrier) (hw : QRat.lt QRat.zero (V.inner w w).re) :
    ∃ c : CyclicComp B V π, c.gen = w := by
  have h1 : IsOrthogList V ([B.one].map fun b => (π.act b).toFun w) := by
    simp only [List.map, π.act_one]
    exact ⟨hw, (fun _ h => by cases h), trivial⟩
  obtain ⟨bs, hbs, hsp⟩ := build_cyclic_aux π hgs_all hspan_all w hw gs_all.length [B.one] h1
    (Nat.sub_le _ _)
  exact ⟨⟨w, hw, bs, hbs, hsp⟩, rfl⟩

private theorem isOrthogList_append {H : PreHilbert} {l1 l2 : List H.Carrier}
    (h1 : IsOrthogList H l1) (h2 : IsOrthogList H l2)
    (hcross : ∀ u ∈ l1, ∀ v ∈ l2, H.inner u v = QComplex.zero) :
    IsOrthogList H (l1 ++ l2) := by
  induction l1 with
  | nil => exact h2
  | cons a rest ih =>
    refine ⟨h1.1, ?_, ih h1.2.2 (fun u hu => hcross u (List.Mem.tail _ hu))⟩
    intro v hv
    cases List.mem_append.mp hv with
    | inl hm => exact h1.2.1 v hm
    | inr hm => exact hcross a (List.Mem.head _) v hm

private theorem gramSchmidt_in_orth_complement {H : PreHilbert} {done : List H.Carrier}
    (vs : List H.Carrier) (hvs : ∀ v ∈ vs, ∀ d ∈ done, H.inner d v = QComplex.zero) :
    ∀ u ∈ gramSchmidt H vs, ∀ d ∈ done, H.inner d u = QComplex.zero := by
  induction vs with
  | nil => intro _ h; cases h
  | cons a rest ih =>
    have ih' := ih (fun v hv => hvs v (List.Mem.tail _ hv))
    unfold gramSchmidt
    dsimp only
    cases qratDecEq (H.inner (orthRem H (gramSchmidt H rest) a)
        (orthRem H (gramSchmidt H rest) a)).re QRat.zero with
    | isTrue _ => exact ih'
    | isFalse _ =>
      intro u hu d hd
      cases hu with
      | head =>
        unfold orthRem
        rw [H.inner_add_right, ph_inner_neg_right, hvs a (List.Mem.head _) d hd,
            ph_inner_orthProj_zero_of_orthog (fun u' hu' => ih' u' hu' d hd) a,
            qc_zero_add]
        exact qc_ext qrat_neg_zero qrat_neg_zero
      | tail _ hm => exact ih' u hm d hd

private def PairwiseOrthogComps {B : CStarAlg} {V : PreHilbert} {π : StarRep B V} :
    List (CyclicComp B V π) → Prop
  | [] => True
  | c :: rest =>
      (∀ c' ∈ rest, ∀ a b : B.Carrier,
        V.inner ((π.act a).toFun c.gen) ((π.act b).toFun c'.gen) = QComplex.zero) ∧
      PairwiseOrthogComps rest

private def sumCycProj {B : CStarAlg} {V : PreHilbert} {π : StarRep B V} :
    List (CyclicComp B V π) → V.Carrier → V.Carrier
  | [], _ => V.zero
  | c :: rest, v => V.add (orthProj V (cycVecs c) v) (sumCycProj rest v)

private theorem cyc_decomp_aux {B : CStarAlg} {V : PreHilbert} (π : StarRep B V)
    {gs_all : List V.Carrier} (hgs_all : IsOrthogList V gs_all)
    (hspan_all : ∀ v : V.Carrier, orthRem V gs_all v = V.zero) :
    ∀ (n : Nat) (done : List V.Carrier) (gs : List V.Carrier),
      (∀ u ∈ done, ∀ a : B.Carrier, ∀ v : V.Carrier,
        (∀ d ∈ done, V.inner d v = QComplex.zero) → V.inner u ((π.act a).toFun v) = QComplex.zero) →
      IsOrthogList V gs →
      (∀ u ∈ gs, ∀ d ∈ done, V.inner d u = QComplex.zero) →
      (∀ v : V.Carrier, (∀ d ∈ done, V.inner d v = QComplex.zero) → orthRem V gs v = V.zero) →
      gs.length ≤ n →
      ∃ cs : List (CyclicComp B V π),
        PairwiseOrthogComps cs ∧
        (∀ c ∈ cs, ∀ a : B.Carrier, ∀ d ∈ done, V.inner d ((π.act a).toFun c.gen) = QComplex.zero) ∧
        (∀ v : V.Carrier, (∀ d ∈ done, V.inner d v = QComplex.zero) → sumCycProj cs v = v)
  | 0, _, gs, _, _, _, hspan, hlen => by
    cases gs with
    | nil =>
      refine ⟨[], trivial, (fun _ h => by cases h), fun v hv => ?_⟩
      have h0 := hspan v hv
      unfold orthRem at h0
      change V.add v (V.neg V.zero) = V.zero at h0
      rw [ph_neg_zero, ph_add_zero] at h0
      exact h0.symm
    | cons _ rest =>
      change rest.length + 1 ≤ 0 at hlen
      omega
  | n + 1, done, gs, hdone_inv, hgs, hgs_orth, hspan, hlen => by
    cases gs with
    | nil =>
      refine ⟨[], trivial, (fun _ h => by cases h), fun v hv => ?_⟩
      have h0 := hspan v hv
      unfold orthRem at h0
      change V.add v (V.neg V.zero) = V.zero at h0
      rw [ph_neg_zero, ph_add_zero] at h0
      exact h0.symm
    | cons w rest =>
      obtain ⟨c, hc_gen⟩ := exists_cyclic_comp π hgs_all hspan_all w hgs.1
      have hc_orth_done : ∀ a : B.Carrier, ∀ d ∈ done,
          V.inner d ((π.act a).toFun c.gen) = QComplex.zero := by
        intro a d hd
        rw [hc_gen]
        exact hdone_inv d hd a w (hgs_orth w (List.Mem.head _))
      have hc_vecs_orth_done : ∀ u ∈ cycVecs c, ∀ d ∈ done, V.inner d u = QComplex.zero := by
        intro u hu d hd
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hu
        exact hc_orth_done b d hd
      let done' := cycVecs c ++ done
      have hdone'_inv : ∀ u ∈ done', ∀ a : B.Carrier, ∀ v : V.Carrier,
          (∀ d ∈ done', V.inner d v = QComplex.zero) → V.inner u ((π.act a).toFun v) = QComplex.zero := by
        intro u hu a v hv
        cases List.mem_append.mp hu with
        | inl huc =>
          rw [← B.star_invol a, π.act_star, ← (π.act (B.star a)).adj_spec]
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp huc
          rw [← π.act_mul]
          have hsp := c.basis_spans (B.mul (B.star a) b)
          have heq : (π.act (B.mul (B.star a) b)).toFun c.gen =
              orthProj V (cycVecs c) ((π.act (B.mul (B.star a) b)).toFun c.gen) := by
            have h1 : V.add (orthRem V (cycVecs c) ((π.act (B.mul (B.star a) b)).toFun c.gen))
                (orthProj V (cycVecs c) ((π.act (B.mul (B.star a) b)).toFun c.gen)) =
                (π.act (B.mul (B.star a) b)).toFun c.gen := by
              unfold orthRem; rw [V.add_assoc, ph_neg_add, ph_add_zero]
            unfold cycVecs at h1
            rw [hsp, V.zero_add] at h1; exact h1.symm
          rw [heq, ← V.inner_conj]
          have h0 : V.inner v (orthProj V (cycVecs c) ((π.act (B.mul (B.star a) b)).toFun c.gen)) =
              QComplex.zero := by
            apply ph_inner_orthProj_zero_of_orthog
            intro u' hu'
            rw [← V.inner_conj, hv u' (List.mem_append.mpr (Or.inl hu'))]
            exact qc_ext rfl qrat_neg_zero
          rw [h0]
          exact qc_ext rfl qrat_neg_zero
        | inr hud =>
          exact hdone_inv u hud a v (fun d hd => hv d (List.mem_append.mpr (Or.inr hd)))
      let raw_gs' := (w :: rest).map (orthRem V (cycVecs c))
      let gs' := gramSchmidt V raw_gs'
      have hgs'_orth_raw : ∀ u ∈ raw_gs', ∀ d ∈ done', V.inner d u = QComplex.zero := by
        intro u hu d hd
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
        cases List.mem_append.mp hd with
        | inl hdc => exact orthRem_inner_mem c.basis_orthog x d hdc
        | inr hdd =>
          unfold orthRem
          rw [V.inner_add_right, ph_inner_neg_right, hgs_orth x hx d hdd,
              ph_inner_orthProj_zero_of_orthog (fun u' hu' => hc_vecs_orth_done u' hu' d hdd) x,
              qc_zero_add]
          exact qc_ext qrat_neg_zero qrat_neg_zero
      have hgs'_orth : ∀ u ∈ gs', ∀ d ∈ done', V.inner d u = QComplex.zero :=
        gramSchmidt_in_orth_complement raw_gs' hgs'_orth_raw
      have hgs'_span : ∀ v : V.Carrier, (∀ d ∈ done', V.inner d v = QComplex.zero) →
          orthRem V gs' v = V.zero := by
        intro v hv
        have hv_done : ∀ d ∈ done, V.inner d v = QComplex.zero :=
          fun d hd => hv d (List.mem_append.mpr (Or.inr hd))
        have hv_in_gs : orthRem V (w :: rest) v = V.zero := hspan v hv_done
        have hv_eq : v = orthProj V (w :: rest) v := by
          have h1 : V.add (orthRem V (w :: rest) v) (orthProj V (w :: rest) v) = v := by
            unfold orthRem; rw [V.add_assoc, ph_neg_add, ph_add_zero]
          rw [hv_in_gs, V.zero_add] at h1; exact h1.symm
        have hv_rem_c : orthRem V (cycVecs c) v = v := by
          unfold orthRem
          have hp0 : orthProj V (cycVecs c) v = V.zero := by
            have hgen : ∀ (ls : List V.Carrier), (∀ u ∈ ls, V.inner u v = QComplex.zero) →
                orthProj V ls v = V.zero := by
              intro ls hls
              induction ls with
              | nil => rfl
              | cons u rs rih =>
                change V.add (V.smul (QComplex.mul _ (V.inner u v)) u) (orthProj V rs v) = V.zero
                rw [hls u (List.Mem.head _), qc_mul_zero, ph_zero_smul, V.zero_add]
                exact rih (fun u' hu' => hls u' (List.Mem.tail _ hu'))
            exact hgen (cycVecs c) (fun u hu => hv u (List.mem_append.mpr (Or.inl hu)))
          rw [hp0, ph_neg_zero, ph_add_zero]
        have hproj_rem : ∀ (ls : List V.Carrier),
            (∀ x ∈ ls, orthRem V gs' (orthRem V (cycVecs c) x) = V.zero) →
            orthRem V gs' (orthRem V (cycVecs c) (orthProj V ls v)) = V.zero := by
          intro ls hls
          induction ls with
          | nil =>
            change orthRem V gs' (orthRem V (cycVecs c) V.zero) = V.zero
            rw [orthRem_zero, orthRem_zero]
          | cons x rs rih =>
            change orthRem V gs' (orthRem V (cycVecs c) (V.add (V.smul _ x) (orthProj V rs v))) = V.zero
            rw [orthRem_add, orthRem_smul, orthRem_add, orthRem_smul,
                hls x (List.Mem.head _), ph_smul_zero,
                rih (fun y hy => hls y (List.Mem.tail _ hy)), V.zero_add]
        rw [← hv_rem_c]
        conv => lhs; arg 3; arg 3; rw [hv_eq]
        exact hproj_rem (w :: rest) (fun x hx =>
          gramSchmidt_spans_mem V raw_gs' (orthRem V (cycVecs c) x) (List.mem_map_of_mem hx))
      have hcomb_orth : IsOrthogList V (cycVecs c ++ gs') :=
        isOrthogList_append c.basis_orthog (gramSchmidt_isOrthog V raw_gs')
          (fun u hu x hx => hgs'_orth x hx u (List.mem_append.mpr (Or.inl hu)))
      have hcomb_span : ∀ x ∈ cycVecs c ++ gs', orthRem V (w :: rest) x = V.zero := by
        intro x hx
        cases List.mem_append.mp hx with
        | inl hxc => exact hspan x (hc_vecs_orth_done x hxc)
        | inr hxg => exact hspan x (fun d hd => hgs'_orth x hxg d (List.mem_append.mpr (Or.inr hd)))
      have hlen_comb := orthog_length_le_of_spans hgs hcomb_orth hcomb_span
      rw [List.length_append] at hlen_comb
      have hc_nonempty : 1 ≤ (cycVecs c).length := by
        cases hcb : c.basis with
        | nil =>
          exfalso
          have h1 := c.basis_spans B.one
          rw [hcb, π.act_one, hc_gen] at h1
          unfold orthRem at h1
          change V.add w (V.neg V.zero) = V.zero at h1
          rw [ph_neg_zero, ph_add_zero] at h1
          have h0 : (V.inner w w).re = QRat.zero := by rw [h1, ph_inner_zero_left]; rfl
          exact hgs.1.2 h0.symm
        | cons _ _ =>
          unfold cycVecs; rw [hcb]; exact Nat.succ_le_succ (Nat.zero_le _)
      have hgs'_len : gs'.length ≤ n := by
        change (cycVecs c).length + gs'.length ≤ rest.length + 1 at hlen_comb
        change rest.length + 1 ≤ n + 1 at hlen
        omega
      obtain ⟨cs', hcs'_pw, hcs'_orth, hcs'_sum⟩ :=
        cyc_decomp_aux π hgs_all hspan_all n done' gs' hdone'_inv
          (gramSchmidt_isOrthog V raw_gs') hgs'_orth hgs'_span hgs'_len
      refine ⟨c :: cs', ?_, ?_, ?_⟩
      · refine ⟨?_, hcs'_pw⟩
        intro c' hc' a b
        have hsp := c.basis_spans a
        have heq : (π.act a).toFun c.gen = orthProj V (cycVecs c) ((π.act a).toFun c.gen) := by
          have h1 : V.add (orthRem V (cycVecs c) ((π.act a).toFun c.gen))
              (orthProj V (cycVecs c) ((π.act a).toFun c.gen)) = (π.act a).toFun c.gen := by
            unfold orthRem; rw [V.add_assoc, ph_neg_add, ph_add_zero]
          unfold cycVecs at h1
          rw [hsp, V.zero_add] at h1; exact h1.symm
        rw [heq, ← V.inner_conj]
        have h0 : V.inner ((π.act b).toFun c'.gen)
            (orthProj V (cycVecs c) ((π.act a).toFun c.gen)) = QComplex.zero := by
          apply ph_inner_orthProj_zero_of_orthog
          intro u hu
          rw [← V.inner_conj, hcs'_orth c' hc' b u (List.mem_append.mpr (Or.inl hu))]
          exact qc_ext rfl qrat_neg_zero
        rw [h0]
        exact qc_ext rfl qrat_neg_zero
      · intro c' hc' a d hd
        cases hc' with
        | head => exact hc_orth_done a d hd
        | tail _ hm => exact hcs'_orth c' hm a d (List.mem_append.mpr (Or.inr hd))
      · intro v hv
        change V.add (orthProj V (cycVecs c) v) (sumCycProj cs' v) = v
        have hrem_orth : ∀ d ∈ done', V.inner d (orthRem V (cycVecs c) v) = QComplex.zero := by
          intro d hd
          cases List.mem_append.mp hd with
          | inl hdc => exact orthRem_inner_mem c.basis_orthog v d hdc
          | inr hdd =>
            unfold orthRem
            rw [V.inner_add_right, ph_inner_neg_right, hv d hdd,
                ph_inner_orthProj_zero_of_orthog (fun u hu => hc_vecs_orth_done u hu d hdd) v,
                qc_zero_add]
            exact qc_ext qrat_neg_zero qrat_neg_zero
        have hsum_rem := hcs'_sum (orthRem V (cycVecs c) v) hrem_orth
        have hsum_eq : sumCycProj cs' (orthRem V (cycVecs c) v) = sumCycProj cs' v := by
          have hgen : ∀ (l : List (CyclicComp B V π)),
              (∀ c' ∈ l, ∀ u ∈ cycVecs c', ∀ u0 ∈ cycVecs c, V.inner u u0 = QComplex.zero) →
              sumCycProj l (orthRem V (cycVecs c) v) = sumCycProj l v := by
            intro l hl
            induction l with
            | nil => rfl
            | cons c' lrest lih =>
              change V.add (orthProj V (cycVecs c') (orthRem V (cycVecs c) v)) (sumCycProj lrest _) =
                V.add (orthProj V (cycVecs c') v) (sumCycProj lrest v)
              rw [lih (fun c'' hc'' => hl c'' (List.Mem.tail _ hc''))]
              congr 1
              have hproj_sub : ∀ (us : List V.Carrier),
                  (∀ u ∈ us, ∀ u0 ∈ cycVecs c, V.inner u u0 = QComplex.zero) →
                  orthProj V us (orthRem V (cycVecs c) v) = orthProj V us v := by
                intro us hus
                induction us with
                | nil => rfl
                | cons u urest uih =>
                  change V.add (V.smul (QComplex.mul _ (V.inner u (orthRem V (cycVecs c) v))) u)
                      (orthProj V urest _) =
                    V.add (V.smul (QComplex.mul _ (V.inner u v)) u) (orthProj V urest v)
                  rw [uih (fun u' hu' => hus u' (List.Mem.tail _ hu'))]
                  congr 2
                  unfold orthRem
                  rw [V.inner_add_right, ph_inner_neg_right,
                      ph_inner_orthProj_zero_of_orthog (hus u (List.Mem.head _)) v]
                  have hneg0 : qcNeg QComplex.zero = QComplex.zero := qc_ext qrat_neg_zero qrat_neg_zero
                  rw [hneg0, qc_add_zero]
              exact hproj_sub (cycVecs c') (hl c' (List.Mem.head _))
          exact hgen cs' (fun c' hc' u hu u0 hu0 => by
            obtain ⟨b', _, rfl⟩ := List.mem_map.mp hu
            rw [← V.inner_conj, hcs'_orth c' hc' b' u0 (List.mem_append.mpr (Or.inl hu0))]
            exact qc_ext rfl qrat_neg_zero)
        rw [← hsum_eq, hsum_rem]
        unfold orthRem
        rw [V.add_comm (orthProj V (cycVecs c) v), V.add_assoc, ph_neg_add, ph_add_zero]

private theorem exists_cyclic_decomp {B : CStarAlg} (π : FinDimRep B) :
    ∃ cs : List (CyclicComp B π.space π.rep),
      PairwiseOrthogComps cs ∧ ∀ v : π.space.Carrier, sumCycProj cs v = v := by
  obtain ⟨gs, hgs, hspan⟩ := exists_orthog_basis_of_finSpan π.fin_dim
  obtain ⟨cs, hpw, _, hsum⟩ :=
    cyc_decomp_aux π.rep hgs hspan gs.length [] gs
      (fun _ h => by cases h) hgs (fun _ _ _ h => by cases h)
      (fun v _ => hspan v) (Nat.le_refl _)
  exact ⟨cs, hpw, fun v => hsum v (fun _ h => by cases h)⟩

private def vecState {B : CStarAlg} {V : PreHilbert} {π : StarRep B V}
    (c : CyclicComp B V π) : State B where
  eval := fun b =>
    QComplex.mul (QComplex.ofRat (qratInv (V.inner c.gen c.gen).re))
      (V.inner c.gen ((π.act b).toFun c.gen))
  map_add := fun a b => by rw [π.act_add, V.inner_add_right, qc_left_distrib]
  map_smul := fun k a => by
    rw [π.act_smul, V.inner_smul_right, ← qc_mul_assoc,
        qc_mul_comm (QComplex.ofRat _) k, qc_mul_assoc]
  map_one := by
    rw [π.act_one]
    let r := (V.inner c.gen c.gen).re
    have hr : V.inner c.gen c.gen = QComplex.ofRat r := ph_inner_self_eq_ofRat V c.gen
    change QComplex.mul (QComplex.ofRat (qratInv r)) (V.inner c.gen c.gen) = QComplex.one
    rw [hr, ← qc_ofRat_mul, qrat_inv_mul (fun h0 => c.gen_pos.2 h0.symm)]
    rfl
  map_star := fun a => by
    rw [π.act_star, ← (π.act a).adj_spec, qc_conj_mul, qc_conj_ofRat, V.inner_conj]
  pos_im := fun a ha => by
    change QRat.add (QRat.mul _ (V.inner c.gen ((π.act a).toFun c.gen)).im)
      (QRat.mul QRat.zero _) = QRat.zero
    rw [(π.act_pos a c.gen ha).1, qrat_mul_zero, qrat_zero_mul, qrat_add_zero]
  pos_re := fun a ha => by
    change QRat.le QRat.zero (QRat.add (QRat.mul _ (V.inner c.gen ((π.act a).toFun c.gen)).re)
      (QRat.neg (QRat.mul QRat.zero _)))
    rw [qrat_zero_mul, qrat_neg_zero, qrat_add_zero]
    exact qrat_mul_nonneg (qrat_inv_pos c.gen_pos).1 (π.act_pos a c.gen ha).2

private theorem vecState_gns_finSpan {B : CStarAlg} {V : PreHilbert} {π : StarRep B V}
    (c : CyclicComp B V π) : HasFinSpan (gnsAlg B (vecState c)) := by
  let τ := vecState c
  refine ⟨c.basis.map (gnsAlgMk B τ), fun h => ?_⟩
  refine Quotient.inductionOn (s := gnsModSetoid (selfHilbertMod B) τ) h fun (a : B.Carrier) => ?_
  let coeffs := c.basis.map fun b =>
    QComplex.mul (QComplex.ofRat (qratInv (V.inner ((π.act b).toFun c.gen) ((π.act b).toFun c.gen)).re))
      (V.inner ((π.act b).toFun c.gen) ((π.act a).toFun c.gen))
  refine ⟨coeffs, by simp only [coeffs, List.length_map], ?_⟩
  have hlin : LinCombH (gnsAlg B τ) (coeffs.zip (c.basis.map (gnsAlgMk B τ))) =
      gnsAlgMk B τ (projCoeffB π c.gen c.basis ((π.act a).toFun c.gen)) := by
    unfold coeffs projCoeffB
    induction c.basis with
    | nil => rfl
    | cons b rest ih =>
      change (gnsAlg B τ).add ((gnsAlg B τ).smul _ (gnsAlgMk B τ b))
          (LinCombH (gnsAlg B τ) ((rest.map _).zip (rest.map (gnsAlgMk B τ)))) =
        gnsAlgMk B τ (B.add (B.smul _ b) (linCombB B _))
      rw [ih]; rfl
  rw [hlin]
  apply Quotient.sound
  let d := B.add a (B.neg (projCoeffB π c.gen c.basis ((π.act a).toFun c.gen)))
  have hd : (π.act d).toFun c.gen = V.zero := by
    unfold d
    rw [π.act_add, starRep_act_neg, starRep_projCoeffB]
    exact c.basis_spans a
  change (τ.eval (B.mul (B.star d) d)).re = QRat.zero
  have heval : τ.eval (B.mul (B.star d) d) = QComplex.zero := by
    change QComplex.mul _ (V.inner c.gen ((π.act (B.mul (B.star d) d)).toFun c.gen)) = QComplex.zero
    have h0 := (π.act (B.star d)).map_smul QComplex.zero V.zero
    rw [ph_zero_smul, ph_zero_smul] at h0
    rw [π.act_mul, hd, h0, ph_inner_zero_right, qc_mul_zero]
  rw [heval]; rfl

private def zeroPreHilbert : PreHilbert where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  smul := fun _ _ => PUnit.unit
  grading := fun _ => PUnit.unit
  inner := fun _ _ => QComplex.zero
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_neg := fun _ => rfl
  smul_one := fun _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl
  smul_mul_assoc := fun _ _ _ => rfl
  grading_add := fun _ _ => rfl
  grading_smul := fun _ _ => rfl
  grading_invol := fun _ => rfl
  grading_unitary := fun _ _ => rfl
  inner_add_right := fun _ _ _ => (qc_add_zero QComplex.zero).symm
  inner_smul_right := fun c _ _ => (qc_mul_zero c).symm
  inner_conj := fun _ _ => qc_ext rfl qrat_neg_zero
  inner_self_im := fun _ => rfl
  inner_self_nonneg := fun _ => qrat_le_refl QRat.zero
  inner_self_eq_zero := fun _ _ => rfl

private def zeroFredholm (A : CStarAlg) : FredholmModule A where
  space := zeroPreHilbert
  rep := fun _ => {
    toFun := fun _ => PUnit.unit
    adj := fun _ => PUnit.unit
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
    adj_spec := fun _ _ => rfl
    bounded := ⟨QRat.zero, qrat_le_refl QRat.zero, fun _ => by
      change QRat.le QRat.zero (QRat.mul QRat.zero QRat.zero)
      rw [qrat_zero_mul]; exact qrat_le_refl _⟩
  }
  opF := {
    toFun := fun _ => PUnit.unit
    adj := fun _ => PUnit.unit
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
    adj_spec := fun _ _ => rfl
    bounded := ⟨QRat.zero, qrat_le_refl QRat.zero, fun _ => by
      change QRat.le QRat.zero (QRat.mul QRat.zero QRat.zero)
      rw [qrat_zero_mul]; exact qrat_le_refl _⟩
  }
  rep_one := fun _ => rfl
  rep_add := fun _ _ _ => rfl
  rep_smul := fun _ _ _ => rfl
  rep_mul := fun _ _ _ => rfl
  rep_star := fun _ _ => rfl
  rep_even := fun _ _ => rfl
  opF_odd := fun _ => rfl
  comm_compact := fun _ eps _ => ⟨[], fun _ => by
    change QRat.le QRat.zero (QRat.mul eps QRat.zero)
    rw [qrat_mul_zero]; exact qrat_le_refl _⟩
  sq_compact := fun _ eps _ => ⟨[], fun _ => by
    change QRat.le QRat.zero (QRat.mul eps QRat.zero)
    rw [qrat_mul_zero]; exact qrat_le_refl _⟩
  sa_compact := fun _ eps _ => ⟨[], fun _ => by
    change QRat.le QRat.zero (QRat.mul eps QRat.zero)
    rw [qrat_mul_zero]; exact qrat_le_refl _⟩

private def weightedSumPreHilbert (w : QRat) (hw : QRat.lt QRat.zero w)
    (H1 H2 : PreHilbert) : PreHilbert where
  Carrier := H1.Carrier × H2.Carrier
  zero := (H1.zero, H2.zero)
  add := fun x y => (H1.add x.1 y.1, H2.add x.2 y.2)
  neg := fun x => (H1.neg x.1, H2.neg x.2)
  smul := fun c x => (H1.smul c x.1, H2.smul c x.2)
  grading := fun x => (H1.grading x.1, H2.grading x.2)
  inner := fun x y => QComplex.add (QComplex.mul (QComplex.ofRat w) (H1.inner x.1 y.1)) (H2.inner x.2 y.2)
  add_assoc := fun x y z => Prod.ext (H1.add_assoc x.1 y.1 z.1) (H2.add_assoc x.2 y.2 z.2)
  add_comm := fun x y => Prod.ext (H1.add_comm x.1 y.1) (H2.add_comm x.2 y.2)
  zero_add := fun x => Prod.ext (H1.zero_add x.1) (H2.zero_add x.2)
  add_neg := fun x => Prod.ext (H1.add_neg x.1) (H2.add_neg x.2)
  smul_one := fun x => Prod.ext (H1.smul_one x.1) (H2.smul_one x.2)
  smul_add := fun c x y => Prod.ext (H1.smul_add c x.1 y.1) (H2.smul_add c x.2 y.2)
  add_smul := fun c d x => Prod.ext (H1.add_smul c d x.1) (H2.add_smul c d x.2)
  smul_mul_assoc := fun c d x => Prod.ext (H1.smul_mul_assoc c d x.1) (H2.smul_mul_assoc c d x.2)
  grading_add := fun x y => Prod.ext (H1.grading_add x.1 y.1) (H2.grading_add x.2 y.2)
  grading_smul := fun c x => Prod.ext (H1.grading_smul c x.1) (H2.grading_smul c x.2)
  grading_invol := fun x => Prod.ext (H1.grading_invol x.1) (H2.grading_invol x.2)
  grading_unitary := fun x y => by rw [H1.grading_unitary, H2.grading_unitary]
  inner_add_right := fun x y z => by
    rw [H1.inner_add_right, H2.inner_add_right, qc_left_distrib,
        qc_add_assoc, ← qc_add_assoc (QComplex.mul (QComplex.ofRat w) (H1.inner x.1 z.1)),
        qc_add_comm (QComplex.mul (QComplex.ofRat w) (H1.inner x.1 z.1)) (H2.inner x.2 y.2),
        qc_add_assoc, qc_add_assoc]
  inner_smul_right := fun c x y => by
    rw [H1.inner_smul_right, H2.inner_smul_right, qc_left_distrib,
        ← qc_mul_assoc, qc_mul_comm (QComplex.ofRat w) c, qc_mul_assoc]
  inner_conj := fun x y => by
    rw [qc_conj_add, qc_conj_mul, qc_conj_ofRat, H1.inner_conj, H2.inner_conj]
  inner_self_im := fun x => by
    change QRat.add (QRat.add (QRat.mul w (H1.inner x.1 x.1).im) (QRat.mul QRat.zero _))
      (H2.inner x.2 x.2).im = QRat.zero
    rw [H1.inner_self_im, H2.inner_self_im, qrat_mul_zero, qrat_zero_mul, qrat_add_zero, qrat_add_zero]
  inner_self_nonneg := fun x => by
    change QRat.le QRat.zero (QRat.add (QRat.add (QRat.mul w (H1.inner x.1 x.1).re)
      (QRat.neg (QRat.mul QRat.zero _))) (H2.inner x.2 x.2).re)
    rw [qrat_zero_mul, qrat_neg_zero, qrat_add_zero]
    have h := qrat_add_le_add (qrat_mul_nonneg hw.1 (H1.inner_self_nonneg x.1)) (H2.inner_self_nonneg x.2)
    rw [qrat_add_zero] at h; exact h
  inner_self_eq_zero := fun x hx => by
    change QRat.add (QRat.add (QRat.mul w (H1.inner x.1 x.1).re)
      (QRat.neg (QRat.mul QRat.zero _))) (H2.inner x.2 x.2).re = QRat.zero at hx
    rw [qrat_zero_mul, qrat_neg_zero, qrat_add_zero] at hx
    have h1nonneg := qrat_mul_nonneg hw.1 (H1.inner_self_nonneg x.1)
    have h2nonneg := H2.inner_self_nonneg x.2
    have h1le : QRat.le (QRat.mul w (H1.inner x.1 x.1).re) QRat.zero := by
      have h := qrat_add_le_add_left (QRat.mul w (H1.inner x.1 x.1).re) h2nonneg
      rw [qrat_add_zero, hx] at h; exact h
    have h1eq : QRat.mul w (H1.inner x.1 x.1).re = QRat.zero := qrat_le_antisymm h1le h1nonneg
    have hx1 : (H1.inner x.1 x.1).re = QRat.zero := by
      have h := congrArg (QRat.mul (qratInv w)) h1eq
      rw [← qrat_mul_assoc, qrat_inv_mul (fun h0 => hw.2 h0.symm), qrat_one_mul, qrat_mul_zero] at h
      exact h
    have hx2 : (H2.inner x.2 x.2).re = QRat.zero := by
      rw [h1eq, qrat_zero_add] at hx; exact hx
    exact Prod.ext (H1.inner_self_eq_zero x.1 hx1) (H2.inner_self_eq_zero x.2 hx2)

private theorem weightedSum_normSq {w : QRat} (hw : QRat.lt QRat.zero w)
    (H1 H2 : PreHilbert) (x : (weightedSumPreHilbert w hw H1 H2).Carrier) :
    ((weightedSumPreHilbert w hw H1 H2).inner x x).re =
      QRat.add (QRat.mul w (H1.inner x.1 x.1).re) (H2.inner x.2 x.2).re := by
  change QRat.add (QRat.add (QRat.mul w (H1.inner x.1 x.1).re)
    (QRat.neg (QRat.mul QRat.zero _))) (H2.inner x.2 x.2).re = _
  rw [qrat_zero_mul, qrat_neg_zero, qrat_add_zero]

private def weightedSumOp {w : QRat} (hw : QRat.lt QRat.zero w)
    {H1 H2 : PreHilbert} (T1 : BoundedOp H1) (T2 : BoundedOp H2) :
    BoundedOp (weightedSumPreHilbert w hw H1 H2) where
  toFun := fun x => (T1.toFun x.1, T2.toFun x.2)
  adj := fun x => (T1.adj x.1, T2.adj x.2)
  map_add := fun x y => Prod.ext (T1.map_add x.1 y.1) (T2.map_add x.2 y.2)
  map_smul := fun c x => Prod.ext (T1.map_smul c x.1) (T2.map_smul c x.2)
  adj_spec := fun x y => by
    change QComplex.add (QComplex.mul (QComplex.ofRat w) (H1.inner (T1.toFun x.1) y.1))
        (H2.inner (T2.toFun x.2) y.2) =
      QComplex.add (QComplex.mul (QComplex.ofRat w) (H1.inner x.1 (T1.adj y.1)))
        (H2.inner x.2 (T2.adj y.2))
    rw [T1.adj_spec, T2.adj_spec]
  bounded := by
    obtain ⟨C1, hC1, hb1⟩ := T1.bounded
    obtain ⟨C2, hC2, hb2⟩ := T2.bounded
    refine ⟨qratMax C1 C2, qrat_le_trans hC1 (qrat_le_max_left C1 C2), fun x => ?_⟩
    have hn1 := weightedSum_normSq hw H1 H2 (T1.toFun x.1, T2.toFun x.2)
    have hn2 := weightedSum_normSq hw H1 H2 x
    change ((weightedSumPreHilbert w hw H1 H2).inner (T1.toFun x.1, T2.toFun x.2)
        (T1.toFun x.1, T2.toFun x.2)).re.le
      (QRat.mul (qratMax C1 C2) ((weightedSumPreHilbert w hw H1 H2).inner x x).re)
    rw [hn1, hn2, qrat_left_distrib]
    refine qrat_add_le_add ?_ ?_
    · have h1 := qrat_le_trans (hb1 x.1)
        (qrat_mul_le_mul_of_nonneg_right (H1.inner_self_nonneg x.1) (qrat_le_max_left C1 C2))
      have h2 := qrat_mul_le_mul_of_nonneg_left hw.1 h1
      rw [← qrat_mul_assoc, qrat_mul_comm w (qratMax C1 C2), qrat_mul_assoc] at h2
      exact h2
    · exact qrat_le_trans (hb2 x.2)
        (qrat_mul_le_mul_of_nonneg_right (H2.inner_self_nonneg x.2) (qrat_le_max_right C1 C2))

private theorem weightedSum_isCompactH {w : QRat} (hw : QRat.lt QRat.zero w)
    {H1 H2 : PreHilbert} {T1 : H1.Carrier → H1.Carrier} {T2 : H2.Carrier → H2.Carrier}
    (hc1 : IsCompactH H1 T1) (hc2 : IsCompactH H2 T2) :
    IsCompactH (weightedSumPreHilbert w hw H1 H2) (fun x => (T1 x.1, T2 x.2)) := by
  intro eps heps
  obtain ⟨p1, hp1⟩ := hc1 eps heps
  obtain ⟨p2, hp2⟩ := hc2 eps heps
  let H := weightedSumPreHilbert w hw H1 H2
  let lp1 : List (H.Carrier × H.Carrier) :=
    p1.map fun p => ((H1.smul (QComplex.ofRat (qratInv w)) p.1, H2.zero), (p.2, H2.zero))
  let lp2 : List (H.Carrier × H.Carrier) :=
    p2.map fun p => ((H1.zero, p.1), (H1.zero, p.2))
  have hfr1 : ∀ z : H.Carrier, FiniteRankSum H lp1 z = (FiniteRankSum H1 p1 z.1, H2.zero) := by
    intro z
    unfold lp1
    clear hp1
    induction p1 with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map, FiniteRankSum]
      rw [ih]
      apply Prod.ext
      · change H1.add (H1.smul (QComplex.add (QComplex.mul (QComplex.ofRat w) (H1.inner p.2 z.1))
            (H2.inner H2.zero z.2)) (H1.smul (QComplex.ofRat (qratInv w)) p.1)) _ =
          H1.add (H1.smul (H1.inner p.2 z.1) p.1) _
        rw [ph_inner_zero_left, qc_add_zero, ← H1.smul_mul_assoc,
            qc_mul_comm (QComplex.ofRat w), qc_mul_assoc, ← qc_ofRat_mul,
            qrat_mul_inv (fun h0 => hw.2 h0.symm)]
        change H1.add (H1.smul (QComplex.mul (H1.inner p.2 z.1) QComplex.one) p.1) _ = _
        rw [qc_mul_one]
      · change H2.add (H2.smul _ H2.zero) H2.zero = H2.zero
        rw [ph_smul_zero, H2.zero_add]
  have hfr2 : ∀ z : H.Carrier, FiniteRankSum H lp2 z = (H1.zero, FiniteRankSum H2 p2 z.2) := by
    intro z
    unfold lp2
    clear hp2
    induction p2 with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map, FiniteRankSum]
      rw [ih]
      apply Prod.ext
      · change H1.add (H1.smul _ H1.zero) H1.zero = H1.zero
        rw [ph_smul_zero, H1.zero_add]
      · change H2.add (H2.smul (QComplex.add (QComplex.mul (QComplex.ofRat w) (H1.inner H1.zero z.1))
            (H2.inner p.2 z.2)) p.1) _ =
          H2.add (H2.smul (H2.inner p.2 z.2) p.1) _
        rw [ph_inner_zero_left, qc_mul_zero, qc_zero_add]
  refine ⟨lp1 ++ lp2, fun z => ?_⟩
  dsimp only
  rw [finiteRankSum_append, hfr1, hfr2]
  have hsum : H.add (FiniteRankSum H1 p1 z.1, H2.zero) (H1.zero, FiniteRankSum H2 p2 z.2) =
      (FiniteRankSum H1 p1 z.1, FiniteRankSum H2 p2 z.2) :=
    Prod.ext (ph_add_zero H1 _) (H2.zero_add _)
  rw [hsum, weightedSum_normSq, weightedSum_normSq, qrat_left_distrib]
  refine qrat_add_le_add ?_ (hp2 z.2)
  have h1 := qrat_mul_le_mul_of_nonneg_left hw.1 (hp1 z.1)
  rw [← qrat_mul_assoc, qrat_mul_comm w eps, qrat_mul_assoc] at h1
  exact h1

private def weightedSumFredholm (A : CStarAlg) (w : QRat) (hw : QRat.lt QRat.zero w)
    (M1 M2 : FredholmModule A) : FredholmModule A where
  space := weightedSumPreHilbert w hw M1.space M2.space
  rep := fun a => weightedSumOp hw (M1.rep a) (M2.rep a)
  opF := weightedSumOp hw M1.opF M2.opF
  rep_one := fun x => Prod.ext (M1.rep_one x.1) (M2.rep_one x.2)
  rep_add := fun a b x => Prod.ext (M1.rep_add a b x.1) (M2.rep_add a b x.2)
  rep_smul := fun c a x => Prod.ext (M1.rep_smul c a x.1) (M2.rep_smul c a x.2)
  rep_mul := fun a b x => Prod.ext (M1.rep_mul a b x.1) (M2.rep_mul a b x.2)
  rep_star := fun a x => Prod.ext (M1.rep_star a x.1) (M2.rep_star a x.2)
  rep_even := fun a x => Prod.ext (M1.rep_even a x.1) (M2.rep_even a x.2)
  opF_odd := fun x => Prod.ext (M1.opF_odd x.1) (M2.opF_odd x.2)
  comm_compact := fun a => by
    exact weightedSum_isCompactH hw
      (T1 := fun x => M1.space.add ((M1.rep a).toFun (M1.opF.toFun x)) (M1.space.neg (M1.opF.toFun ((M1.rep a).toFun x))))
      (T2 := fun x => M2.space.add ((M2.rep a).toFun (M2.opF.toFun x)) (M2.space.neg (M2.opF.toFun ((M2.rep a).toFun x))))
      (M1.comm_compact a) (M2.comm_compact a)
  sq_compact := fun a => by
    exact weightedSum_isCompactH hw
      (T1 := fun x => (M1.rep a).toFun (M1.space.add (M1.opF.toFun (M1.opF.toFun x)) (M1.space.neg x)))
      (T2 := fun x => (M2.rep a).toFun (M2.space.add (M2.opF.toFun (M2.opF.toFun x)) (M2.space.neg x)))
      (M1.sq_compact a) (M2.sq_compact a)
  sa_compact := fun a => by
    exact weightedSum_isCompactH hw
      (T1 := fun x => (M1.rep a).toFun (M1.space.add (M1.opF.toFun x) (M1.space.neg (M1.opF.adj x))))
      (T2 := fun x => (M2.rep a).toFun (M2.space.add (M2.opF.toFun x) (M2.space.neg (M2.opF.adj x))))
      (M1.sa_compact a) (M2.sa_compact a)

private theorem build_tensor_from_comps {A B : CStarAlg} {V : PreHilbert} (π : StarRep B V)
    (C : KasparovCycle A B) :
    ∀ (cs : List (CyclicComp B V π)), PairwiseOrthogComps cs →
      ∃ (M : FredholmModule A) (Φ : C.mod.Carrier → V.Carrier → M.space.Carrier),
        (∀ h : M.space.Carrier, ∃ pairs : List (C.mod.Carrier × V.Carrier),
          h = pairs.foldr (fun p acc => M.space.add (Φ p.1 p.2) acc) M.space.zero) ∧
        (∀ x y v, Φ (C.mod.add x y) v = M.space.add (Φ x v) (Φ y v)) ∧
        (∀ x v w, Φ x (V.add v w) = M.space.add (Φ x v) (Φ x w)) ∧
        (∀ c x v, Φ (C.mod.smulC c x) v = M.space.smul c (Φ x v)) ∧
        (∀ c x v, Φ x (V.smul c v) = M.space.smul c (Φ x v)) ∧
        (∀ x b v, Φ (C.mod.smulB x b) v = Φ x ((π.act b).toFun v)) ∧
        (∀ x v, M.space.grading (Φ x v) = Φ (C.mod.grading x) v) ∧
        (∀ x y v w, M.space.inner (Φ x v) (Φ y w) =
          V.inner (sumCycProj cs v) ((π.act (C.mod.inner x y)).toFun (sumCycProj cs w))) ∧
        (∀ a x v, (M.rep a).toFun (Φ x v) = Φ ((C.rep a).toFun x) v) ∧
        (∀ x v, M.opF.toFun (Φ x v) = Φ (C.opF.toFun x) v) ∧
        (IsDegenerateCycle C → IsDegenerateFredholm M)
  | [], _ =>
    ⟨zeroFredholm A, fun _ _ => PUnit.unit,
     fun _ => ⟨[], rfl⟩,
     fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
     fun _ _ _ => rfl, fun _ _ => rfl,
     fun _ _ _ _ => by change QComplex.zero = V.inner V.zero _; rw [ph_inner_zero_left],
     fun _ _ _ => rfl, fun _ _ => rfl,
     fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | c :: rest, hpw => by
    obtain ⟨M2, Φ2, hsurj2, haddL2, haddR2, hsmulL2, hsmulR2, hbal2, hgr2, hip2, hrep2, hopF2, hdeg2⟩ :=
      build_tensor_from_comps π C rest hpw.2
    let τ := vecState c
    obtain ⟨M1, Φ1, hpush1, hrep1, hopF1, hdeg1⟩ :=
      gns_fredholm_of_finSpan τ (gnsAlg_is_gns B τ) (vecState_gns_finSpan c) C
    let w := (V.inner c.gen c.gen).re
    let M := weightedSumFredholm A w c.gen_pos M1 M2
    let Φ : C.mod.Carrier → V.Carrier → M.space.Carrier := fun x v =>
      (Φ1 (C.mod.smulB x (projCoeffB π c.gen c.basis v)), Φ2 x v)
    have hbal1 : ∀ (x : C.mod.Carrier) (b : B.Carrier) (v : V.Carrier),
        Φ1 (C.mod.smulB (C.mod.smulB x b) (projCoeffB π c.gen c.basis v)) =
          Φ1 (C.mod.smulB x (projCoeffB π c.gen c.basis ((π.act b).toFun v))) := by
      intro x b v
      rw [← C.mod.smulB_mul]
      let a1 := B.mul b (projCoeffB π c.gen c.basis v)
      let a2 := projCoeffB π c.gen c.basis ((π.act b).toFun v)
      have ha_eq : (π.act a1).toFun c.gen = (π.act a2).toFun c.gen := by
        unfold a1 a2
        rw [π.act_mul, starRep_projCoeffB, starRep_projCoeffB]
        have hsplit : v = V.add (orthProj V (cycVecs c) v) (orthRem V (cycVecs c) v) := by
          unfold orthRem; rw [V.add_comm (orthProj V (cycVecs c) v), V.add_assoc, ph_neg_add, ph_add_zero]
        have h1 : (π.act b).toFun v =
            V.add ((π.act b).toFun (orthProj V (cycVecs c) v))
              ((π.act b).toFun (orthRem V (cycVecs c) v)) := by
          conv => lhs; rw [hsplit]
          exact (π.act b).map_add _ _
        rw [h1, orthProj_add]
        have hproj_in : orthProj V (cycVecs c) ((π.act b).toFun (orthProj V (cycVecs c) v)) =
            (π.act b).toFun (orthProj V (cycVecs c) v) := by
          unfold cycVecs
          rw [← starRep_projCoeffB π c.gen c.basis v, ← π.act_mul]
          have hsp := c.basis_spans (B.mul b (projCoeffB π c.gen c.basis v))
          have h2 : V.add (orthRem V (cycVecs c) ((π.act (B.mul b (projCoeffB π c.gen c.basis v))).toFun c.gen))
              (orthProj V (cycVecs c) ((π.act (B.mul b (projCoeffB π c.gen c.basis v))).toFun c.gen)) =
              (π.act (B.mul b (projCoeffB π c.gen c.basis v))).toFun c.gen := by
            unfold orthRem; rw [V.add_assoc, ph_neg_add, ph_add_zero]
          unfold cycVecs at h2
          rw [hsp, V.zero_add] at h2; exact h2
        have hproj_out : orthProj V (cycVecs c) ((π.act b).toFun (orthRem V (cycVecs c) v)) = V.zero := by
          have hgen : ∀ (ls : List V.Carrier),
              (∀ u ∈ ls, V.inner u ((π.act b).toFun (orthRem V (cycVecs c) v)) = QComplex.zero) →
              orthProj V ls ((π.act b).toFun (orthRem V (cycVecs c) v)) = V.zero := by
            intro ls hls
            induction ls with
            | nil => rfl
            | cons u rs rih =>
              change V.add (V.smul (QComplex.mul _ (V.inner u _)) u) (orthProj V rs _) = V.zero
              rw [hls u (List.Mem.head _), qc_mul_zero, ph_zero_smul, V.zero_add]
              exact rih (fun u' hu' => hls u' (List.Mem.tail _ hu'))
          apply hgen (cycVecs c)
          intro u hu
          rw [← B.star_invol b, π.act_star, ← (π.act (B.star b)).adj_spec]
          obtain ⟨b0, _, rfl⟩ := List.mem_map.mp hu
          rw [← π.act_mul]
          have hsp := c.basis_spans (B.mul (B.star b) b0)
          have heq : (π.act (B.mul (B.star b) b0)).toFun c.gen =
              orthProj V (cycVecs c) ((π.act (B.mul (B.star b) b0)).toFun c.gen) := by
            have h2 : V.add (orthRem V (cycVecs c) ((π.act (B.mul (B.star b) b0)).toFun c.gen))
                (orthProj V (cycVecs c) ((π.act (B.mul (B.star b) b0)).toFun c.gen)) =
                (π.act (B.mul (B.star b) b0)).toFun c.gen := by
              unfold orthRem; rw [V.add_assoc, ph_neg_add, ph_add_zero]
            unfold cycVecs at h2
            rw [hsp, V.zero_add] at h2; exact h2.symm
          rw [heq, ← V.inner_conj]
          have h0 : V.inner (orthRem V (cycVecs c) v)
              (orthProj V (cycVecs c) ((π.act (B.mul (B.star b) b0)).toFun c.gen)) = QComplex.zero := by
            apply ph_inner_orthProj_zero_of_orthog
            intro u' hu'
            unfold cycVecs at hu' ⊢
            rw [← V.inner_conj, orthRem_inner_mem c.basis_orthog v u' hu']
            exact qc_ext rfl qrat_neg_zero
          rw [h0]; exact qc_ext rfl qrat_neg_zero
        unfold cycVecs at hproj_in hproj_out ⊢
        rw [hproj_in, hproj_out, ph_add_zero]
      have hdiff0 : (M1.space.inner (M1.space.add (Φ1 (C.mod.smulB x a1)) (M1.space.neg (Φ1 (C.mod.smulB x a2))))
          (M1.space.add (Φ1 (C.mod.smulB x a1)) (M1.space.neg (Φ1 (C.mod.smulB x a2))))).re = QRat.zero := by
        have hd_eq : M1.space.add (Φ1 (C.mod.smulB x a1)) (M1.space.neg (Φ1 (C.mod.smulB x a2))) =
            Φ1 (C.mod.smulB x (B.add a1 (B.neg a2))) := by
          rw [C.mod.smulB_add_right, hm_smulB_neg_right, hpush1.2.1, hm_neg_eq_smulC,
              hpush1.2.2.1, ← ph_neg_eq_smul]
        rw [hd_eq, hpush1.2.2.2.2]
        obtain ⟨K, _, hK⟩ := B.pos_upper_bound (C.mod.inner x x) (C.mod.inner_pos x)
        have hconj := B.pos_conj _ (B.add a1 (B.neg a2)) hK
        rw [B.left_distrib (B.star (B.add a1 (B.neg a2))), B.right_distrib,
            B.smul_mul_right, B.smul_mul_left, B.mul_one, cs_mul_neg, cs_neg_mul] at hconj
        have heq : B.mul (B.mul (B.star (B.add a1 (B.neg a2))) (C.mod.inner x x)) (B.add a1 (B.neg a2)) =
            C.mod.inner (C.mod.smulB x (B.add a1 (B.neg a2))) (C.mod.smulB x (B.add a1 (B.neg a2))) := by
          rw [hm_inner_smulB_left, C.mod.inner_smulB_right, B.mul_assoc]
        rw [heq] at hconj
        have hle := state_le_of_pos_sub τ hconj
        rw [τ.map_smul] at hle
        have hτ0 : τ.eval (B.mul (B.star (B.add a1 (B.neg a2))) (B.add a1 (B.neg a2))) = QComplex.zero := by
          change QComplex.mul _ (V.inner c.gen ((π.act (B.mul (B.star (B.add a1 (B.neg a2))) (B.add a1 (B.neg a2)))).toFun c.gen)) = QComplex.zero
          rw [π.act_mul, π.act_add, starRep_act_neg, ha_eq, V.add_neg]
          have h0 := (π.act (B.star (B.add a1 (B.neg a2)))).map_smul QComplex.zero V.zero
          rw [ph_zero_smul, ph_zero_smul] at h0
          rw [h0, ph_inner_zero_right, qc_mul_zero]
        rw [hτ0, qc_mul_zero] at hle
        exact qrat_le_antisymm hle (state_inner_nonneg C.mod τ _)
      have hsub := M1.space.inner_self_eq_zero _ hdiff0
      have h2 := M1.space.add_assoc (Φ1 (C.mod.smulB x a1)) (M1.space.neg (Φ1 (C.mod.smulB x a2))) (Φ1 (C.mod.smulB x a2))
      rw [hsub, M1.space.zero_add, ph_neg_add, ph_add_zero] at h2
      exact h2.symm
    have hcomp1_inner : ∀ (x y : C.mod.Carrier) (v1 v2 : V.Carrier),
        QComplex.mul (QComplex.ofRat w)
          (M1.space.inner (Φ1 (C.mod.smulB x (projCoeffB π c.gen c.basis v1)))
            (Φ1 (C.mod.smulB y (projCoeffB π c.gen c.basis v2)))) =
        V.inner (orthProj V (cycVecs c) v1)
          ((π.act (C.mod.inner x y)).toFun (orthProj V (cycVecs c) v2)) := by
      intro x y v1 v2
      rw [hpush1.2.2.2.2]
      change QComplex.mul (QComplex.ofRat w)
          (QComplex.mul (QComplex.ofRat (qratInv w))
            (V.inner c.gen ((π.act (C.mod.inner (C.mod.smulB x (projCoeffB π c.gen c.basis v1))
              (C.mod.smulB y (projCoeffB π c.gen c.basis v2)))).toFun c.gen))) = _
      rw [← qc_mul_assoc, ← qc_ofRat_mul, qrat_mul_inv (fun h0 => c.gen_pos.2 h0.symm)]
      change QComplex.mul QComplex.one _ = _
      rw [qc_one_mul, hm_inner_smulB_left, C.mod.inner_smulB_right, π.act_mul, π.act_mul,
          π.act_star, ← (π.act (projCoeffB π c.gen c.basis v1)).adj_spec,
          starRep_projCoeffB, starRep_projCoeffB]; rfl
    have hcross_zero : ∀ (a : B.Carrier) (v1 v2 : V.Carrier),
        V.inner (orthProj V (cycVecs c) v1) ((π.act a).toFun (sumCycProj rest v2)) = QComplex.zero := by
      intro a v1 v2
      have hgen : ∀ (l : List (CyclicComp B V π)),
          (∀ c' ∈ l, ∀ a1 a2 : B.Carrier,
            V.inner ((π.act a1).toFun c.gen) ((π.act a2).toFun c'.gen) = QComplex.zero) →
          V.inner (orthProj V (cycVecs c) v1) ((π.act a).toFun (sumCycProj l v2)) = QComplex.zero := by
        intro l hl
        induction l with
        | nil =>
          change V.inner _ ((π.act a).toFun V.zero) = QComplex.zero
          have h0 := (π.act a).map_smul QComplex.zero V.zero
          rw [ph_zero_smul, ph_zero_smul] at h0
          rw [h0, ph_inner_zero_right]
        | cons c' lrest lih =>
          change V.inner _ ((π.act a).toFun (V.add (orthProj V (cycVecs c') v2) (sumCycProj lrest v2))) = QComplex.zero
          rw [(π.act a).map_add, V.inner_add_right,
              lih (fun c'' hc'' => hl c'' (List.Mem.tail _ hc'')), qc_add_zero]
          unfold cycVecs
          rw [← starRep_projCoeffB π c.gen c.basis v1, ← starRep_projCoeffB π c'.gen c'.basis v2,
              ← π.act_mul]
          exact hl c' (List.Mem.head _) _ _
      exact hgen rest hpw.1
    have hcross_zero2 : ∀ (a : B.Carrier) (v1 v2 : V.Carrier),
        V.inner (sumCycProj rest v1) ((π.act a).toFun (orthProj V (cycVecs c) v2)) = QComplex.zero := by
      intro a v1 v2
      rw [← B.star_invol a, π.act_star, ← (π.act (B.star a)).adj_spec, ← V.inner_conj,
          hcross_zero (B.star a) v2 v1]
      exact qc_ext rfl qrat_neg_zero
    refine ⟨M, Φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨h1, h2⟩
      obtain ⟨x1, hx1⟩ := hpush1.1 h1
      obtain ⟨pairs2, hpairs2⟩ := hsurj2 h2
      have hΦ1_zero_on_rest : ∀ (p : C.mod.Carrier × V.Carrier),
          Φ1 (C.mod.smulB p.1 (projCoeffB π c.gen c.basis (orthRem V (cycVecs c) p.2))) = M1.space.zero := by
        intro p
        have hrem0 : (π.act (projCoeffB π c.gen c.basis (orthRem V (cycVecs c) p.2))).toFun c.gen = V.zero := by
          rw [starRep_projCoeffB]
          have hgen : ∀ (ls : List V.Carrier), (∀ u ∈ ls, V.inner u (orthRem V (cycVecs c) p.2) = QComplex.zero) →
              orthProj V ls (orthRem V (cycVecs c) p.2) = V.zero := by
            intro ls hls
            induction ls with
            | nil => rfl
            | cons u rs rih =>
              change V.add (V.smul (QComplex.mul _ (V.inner u _)) u) (orthProj V rs _) = V.zero
              rw [hls u (List.Mem.head _), qc_mul_zero, ph_zero_smul, V.zero_add]
              exact rih (fun u' hu' => hls u' (List.Mem.tail _ hu'))
          exact hgen (cycVecs c) (orthRem_inner_mem c.basis_orthog p.2)
        have h1' : Φ1 (C.mod.smulB p.1 (projCoeffB π c.gen c.basis (orthRem V (cycVecs c) p.2))) =
            Φ1 (C.mod.smulB p.1 B.zero) := by
          have hb0 := hbal1 p.1 B.zero (orthRem V (cycVecs c) p.2)
          have hact0 : (π.act B.zero).toFun (orthRem V (cycVecs c) p.2) = V.zero := starRep_act_zero π _
          have h0 : Φ1 (C.mod.smulB p.1 (projCoeffB π c.gen c.basis (orthRem V (cycVecs c) p.2))) =
              Φ1 (C.mod.smulB p.1 B.zero) := by
            have hnorm0 : (M1.space.inner (Φ1 (C.mod.smulB p.1 (projCoeffB π c.gen c.basis (orthRem V (cycVecs c) p.2))))
                (Φ1 (C.mod.smulB p.1 (projCoeffB π c.gen c.basis (orthRem V (cycVecs c) p.2))))).re = QRat.zero := by
              have hmul := hcomp1_inner p.1 p.1 (orthRem V (cycVecs c) p.2) (orthRem V (cycVecs c) p.2)
              unfold cycVecs at hmul hrem0
              rw [← starRep_projCoeffB π c.gen c.basis, hrem0, ph_inner_zero_left] at hmul
              have hre := congrArg QComplex.re hmul
              change QRat.add (QRat.mul w (M1.space.inner _ _).re) (QRat.neg (QRat.mul QRat.zero _)) = QRat.zero at hre
              rw [qrat_zero_mul, qrat_neg_zero, qrat_add_zero] at hre
              have hinv := congrArg (QRat.mul (qratInv w)) hre
              rw [← qrat_mul_assoc, qrat_inv_mul (fun h0 => c.gen_pos.2 h0.symm), qrat_one_mul, qrat_mul_zero] at hinv
              exact hinv
            rw [M1.space.inner_self_eq_zero _ hnorm0, hm_smulB_zero_right]
            have hΦ0 := hpush1.2.2.1 QComplex.zero C.mod.zero
            rw [hm_zero_smulC, ph_zero_smul] at hΦ0
            exact hΦ0.symm
          exact h0
        rw [h1', hm_smulB_zero_right]
        have hΦ0 := hpush1.2.2.1 QComplex.zero C.mod.zero
        rw [hm_zero_smulC, ph_zero_smul] at hΦ0
        exact hΦ0
      have hΦ2_zero_on_c : ∀ (x : C.mod.Carrier), Φ2 x c.gen = M2.space.zero := by
        intro x
        have h0 : (M2.space.inner (Φ2 x c.gen) (Φ2 x c.gen)).re = QRat.zero := by
          rw [hip2]
          have hsum0 : sumCycProj rest c.gen = V.zero := by
            have hgen : ∀ (l : List (CyclicComp B V π)),
                (∀ c' ∈ l, ∀ a1 a2 : B.Carrier,
                  V.inner ((π.act a1).toFun c.gen) ((π.act a2).toFun c'.gen) = QComplex.zero) →
                sumCycProj l c.gen = V.zero := by
              intro l hl
              induction l with
              | nil => rfl
              | cons c' lrest lih =>
                change V.add (orthProj V (cycVecs c') c.gen) (sumCycProj lrest c.gen) = V.zero
                rw [lih (fun c'' hc'' => hl c'' (List.Mem.tail _ hc'')), ph_add_zero]
                have hgen2 : ∀ (bs : List B.Carrier),
                    (∀ b ∈ bs, V.inner ((π.act b).toFun c'.gen) c.gen = QComplex.zero) →
                    orthProj V (bs.map fun b => (π.act b).toFun c'.gen) c.gen = V.zero := by
                  intro bs hbs
                  induction bs with
                  | nil => rfl
                  | cons b brest bih =>
                    change V.add (V.smul (QComplex.mul _ (V.inner ((π.act b).toFun c'.gen) c.gen)) _)
                        (orthProj V _ c.gen) = V.zero
                    rw [hbs b (List.Mem.head _), qc_mul_zero, ph_zero_smul, V.zero_add]
                    exact bih (fun b' hb' => hbs b' (List.Mem.tail _ hb'))
                apply hgen2 c'.basis
                intro b _
                rw [← V.inner_conj, ← π.act_one c.gen, hl c' (List.Mem.head _) B.one b]
                exact qc_ext rfl qrat_neg_zero
            exact hgen rest hpw.1
          rw [hsum0, ph_inner_zero_left]; rfl
        exact M2.space.inner_self_eq_zero _ h0
      have hΦ2_rem : ∀ (x : C.mod.Carrier) (v : V.Carrier),
          Φ2 x (orthRem V (cycVecs c) v) = Φ2 x v := by
        intro x v
        have hsplit : v = V.add (orthProj V (cycVecs c) v) (orthRem V (cycVecs c) v) := by
          unfold orthRem; rw [V.add_comm (orthProj V (cycVecs c) v), V.add_assoc, ph_neg_add, ph_add_zero]
        conv => rhs; rw [hsplit]
        rw [haddR2]
        unfold cycVecs
        rw [← starRep_projCoeffB π c.gen c.basis v, ← hbal2, hΦ2_zero_on_c, M2.space.zero_add]
      have hΦ1_gen : Φ1 (C.mod.smulB x1 (projCoeffB π c.gen c.basis c.gen)) = Φ1 x1 := by
        have h1 := hbal1 x1 B.one c.gen
        rw [C.mod.smulB_one, π.act_one] at h1
        have hproj1 : (π.act (projCoeffB π c.gen c.basis c.gen)).toFun c.gen = (π.act B.one).toFun c.gen := by
          rw [starRep_projCoeffB, π.act_one]
          have hsp := c.basis_spans B.one
          rw [π.act_one] at hsp
          have h2 : V.add (orthRem V (cycVecs c) c.gen) (orthProj V (cycVecs c) c.gen) = c.gen := by
            unfold orthRem; rw [V.add_assoc, ph_neg_add, ph_add_zero]
          unfold cycVecs at h2
          rw [hsp, V.zero_add] at h2; exact h2
        have hdiff0 : (M1.space.inner (M1.space.add (Φ1 (C.mod.smulB x1 (projCoeffB π c.gen c.basis c.gen)))
            (M1.space.neg (Φ1 x1)))
            (M1.space.add (Φ1 (C.mod.smulB x1 (projCoeffB π c.gen c.basis c.gen)))
            (M1.space.neg (Φ1 x1)))).re = QRat.zero := by
          have hd_eq : M1.space.add (Φ1 (C.mod.smulB x1 (projCoeffB π c.gen c.basis c.gen)))
              (M1.space.neg (Φ1 x1)) =
              Φ1 (C.mod.smulB x1 (B.add (projCoeffB π c.gen c.basis c.gen) (B.neg B.one))) := by
            rw [C.mod.smulB_add_right, hm_smulB_neg_right, C.mod.smulB_one, hpush1.2.1,
                hm_neg_eq_smulC, hpush1.2.2.1, ← ph_neg_eq_smul]
          rw [hd_eq, hpush1.2.2.2.2]
          obtain ⟨K, _, hK⟩ := B.pos_upper_bound (C.mod.inner x1 x1) (C.mod.inner_pos x1)
          have hconj := B.pos_conj _ (B.add (projCoeffB π c.gen c.basis c.gen) (B.neg B.one)) hK
          rw [B.left_distrib (B.star _), B.right_distrib, B.smul_mul_right, B.smul_mul_left,
              B.mul_one, cs_mul_neg, cs_neg_mul] at hconj
          have heq : B.mul (B.mul (B.star (B.add (projCoeffB π c.gen c.basis c.gen) (B.neg B.one)))
              (C.mod.inner x1 x1)) (B.add (projCoeffB π c.gen c.basis c.gen) (B.neg B.one)) =
              C.mod.inner (C.mod.smulB x1 (B.add (projCoeffB π c.gen c.basis c.gen) (B.neg B.one)))
                (C.mod.smulB x1 (B.add (projCoeffB π c.gen c.basis c.gen) (B.neg B.one))) := by
            rw [hm_inner_smulB_left, C.mod.inner_smulB_right, B.mul_assoc]
          rw [heq] at hconj
          have hle := state_le_of_pos_sub τ hconj
          rw [τ.map_smul] at hle
          have hτ0 : τ.eval (B.mul (B.star (B.add (projCoeffB π c.gen c.basis c.gen) (B.neg B.one)))
              (B.add (projCoeffB π c.gen c.basis c.gen) (B.neg B.one))) = QComplex.zero := by
            change QComplex.mul _ (V.inner c.gen ((π.act (B.mul (B.star _) _)).toFun c.gen)) = QComplex.zero
            rw [π.act_mul, π.act_add, starRep_act_neg, hproj1, V.add_neg]
            have h0 := (π.act (B.star (B.add (projCoeffB π c.gen c.basis c.gen) (B.neg B.one)))).map_smul QComplex.zero V.zero
            rw [ph_zero_smul, ph_zero_smul] at h0
            rw [h0, ph_inner_zero_right, qc_mul_zero]
          rw [hτ0, qc_mul_zero] at hle
          exact qrat_le_antisymm hle (state_inner_nonneg C.mod τ _)
        have hsub := M1.space.inner_self_eq_zero _ hdiff0
        have h2' := M1.space.add_assoc (Φ1 (C.mod.smulB x1 (projCoeffB π c.gen c.basis c.gen)))
          (M1.space.neg (Φ1 x1)) (Φ1 x1)
        rw [hsub, M1.space.zero_add, ph_neg_add, ph_add_zero] at h2'
        exact h2'.symm
      refine ⟨(x1, c.gen) :: pairs2.map (fun p => (p.1, orthRem V (cycVecs c) p.2)), ?_⟩
      have hfold : (pairs2.map (fun p => (p.1, orthRem V (cycVecs c) p.2))).foldr
          (fun p acc => M.space.add (Φ p.1 p.2) acc) M.space.zero = (M1.space.zero, h2) := by
        rw [hpairs2]
        clear hpairs2 h1 hx1 hΦ1_gen h2
        induction pairs2 with
        | nil => rfl
        | cons p prest pih =>
          simp only [List.map, List.foldr]
          rw [pih]
          apply Prod.ext
          · change M1.space.add (Φ1 (C.mod.smulB p.1 (projCoeffB π c.gen c.basis (orthRem V (cycVecs c) p.2)))) M1.space.zero = M1.space.zero
            rw [hΦ1_zero_on_rest p, M1.space.zero_add]
          · change M2.space.add (Φ2 p.1 (orthRem V (cycVecs c) p.2)) _ = M2.space.add (Φ2 p.1 p.2) _
            rw [hΦ2_rem]
      simp only [List.foldr]
      rw [hfold]
      apply Prod.ext
      · change h1 = M1.space.add (Φ1 (C.mod.smulB x1 (projCoeffB π c.gen c.basis c.gen))) M1.space.zero
        rw [hΦ1_gen, ph_add_zero, hx1]
      · change h2 = M2.space.add (Φ2 x1 c.gen) h2
        rw [hΦ2_zero_on_c, M2.space.zero_add]
    · intro x y v
      apply Prod.ext
      · change Φ1 (C.mod.smulB (C.mod.add x y) _) = M1.space.add (Φ1 _) (Φ1 _)
        rw [C.mod.smulB_add_left, hpush1.2.1]
      · exact haddL2 x y v
    · intro x v1 v2
      apply Prod.ext
      · change Φ1 (C.mod.smulB x (projCoeffB π c.gen c.basis (V.add v1 v2))) = M1.space.add (Φ1 _) (Φ1 _)
        rw [projCoeffB_add, C.mod.smulB_add_right, hpush1.2.1]
      · exact haddR2 x v1 v2
    · intro k x v
      apply Prod.ext
      · change Φ1 (C.mod.smulB (C.mod.smulC k x) _) = M1.space.smul k (Φ1 _)
        rw [C.mod.smulB_smulC, hpush1.2.2.1]
      · exact hsmulL2 k x v
    · intro k x v
      apply Prod.ext
      · change Φ1 (C.mod.smulB x (projCoeffB π c.gen c.basis (V.smul k v))) = M1.space.smul k (Φ1 _)
        rw [projCoeffB_smul, C.mod.smulB_smulC_right, hpush1.2.2.1]
      · exact hsmulR2 k x v
    · intro x b v
      exact Prod.ext (hbal1 x b v) (hbal2 x b v)
    · intro x v
      apply Prod.ext
      · change M1.space.grading (Φ1 _) = Φ1 (C.mod.smulB (C.mod.grading x) _)
        rw [← hpush1.2.2.2.1, C.mod.grading_smulB]
      · exact hgr2 x v
    · intro x y v1 v2
      change QComplex.add (QComplex.mul (QComplex.ofRat w) (M1.space.inner _ _)) (M2.space.inner _ _) =
        V.inner (V.add (orthProj V (cycVecs c) v1) (sumCycProj rest v1))
          ((π.act (C.mod.inner x y)).toFun (V.add (orthProj V (cycVecs c) v2) (sumCycProj rest v2)))
      rw [hcomp1_inner, hip2, (π.act (C.mod.inner x y)).map_add, ph_inner_add_left,
          V.inner_add_right, V.inner_add_right, hcross_zero, hcross_zero2,
          qc_add_zero, qc_zero_add]
    · intro a x v
      apply Prod.ext
      · change (M1.rep a).toFun (Φ1 _) = Φ1 (C.mod.smulB ((C.rep a).toFun x) _)
        rw [hrep1, (C.rep a).map_smulB]
      · exact hrep2 a x v
    · intro x v
      apply Prod.ext
      · change M1.opF.toFun (Φ1 _) = Φ1 (C.mod.smulB (C.opF.toFun x) _)
        rw [hopF1, C.opF.map_smulB]
      · exact hopF2 x v
    · intro hdeg
      obtain ⟨h1a, h1b, h1c⟩ := hdeg1 hdeg
      obtain ⟨h2a, h2b, h2c⟩ := hdeg2 hdeg
      exact ⟨fun a x => Prod.ext (h1a a x.1) (h2a a x.2),
        fun a x => Prod.ext (h1b a x.1) (h2b a x.2),
        fun a x => Prod.ext (h1c a x.1) (h2c a x.2)⟩

/-- Part (1): Finite-dimensional *-representation lift (Kasparov product lift). -/
private theorem part1_finDimRep_lift (A B : CStarAlg) (π : FinDimRep B) (C : KasparovCycle A B) :
    ∃ (M : FredholmModule A) (Φ : C.mod.Carrier → π.space.Carrier → M.space.Carrier),
      IsInternalTensorProd C.mod π.space π.rep M.space Φ ∧
      (∀ a x v, (M.rep a).toFun (Φ x v) = Φ ((C.rep a).toFun x) v) ∧
      (∀ x v, M.opF.toFun (Φ x v) = Φ (C.opF.toFun x) v) ∧
      (IsDegenerateCycle C → IsDegenerateFredholm M) := by
  obtain ⟨cs, hpw, hsum⟩ := exists_cyclic_decomp π
  obtain ⟨M, Φ, hsurj, haddL, haddR, hsmulL, hsmulR, hbal, hgr, hip, hrep, hopF, hdeg⟩ :=
    build_tensor_from_comps π.rep C cs hpw
  refine ⟨M, Φ, ⟨hsurj, haddL, haddR, hsmulL, hsmulR, hbal, hgr, fun x y v w => ?_⟩,
    hrep, hopF, hdeg⟩
  rw [hip, hsum v, hsum w]


/-! ## Section 6: Concrete C*-Algebra Witness c₀⁺(ℕ) (Part 5) -/

private def prefixMax (f : Nat → QRat) : Nat → QRat → QRat
  | 0, acc => acc
  | n + 1, acc => prefixMax f n (qratMax (f n) acc)

private theorem prefixMax_ge_acc (f : Nat → QRat) (n : Nat) (acc : QRat) :
    QRat.le acc (prefixMax f n acc) := by
  induction n generalizing acc with
  | zero => exact qrat_le_refl acc
  | succ k ih =>
    exact qrat_le_trans (qrat_le_max_right (f k) acc) (ih (qratMax (f k) acc))

private theorem prefixMax_ge_lt (f : Nat → QRat) (n : Nat) (acc : QRat) {k : Nat} (hk : k < n) :
    QRat.le (f k) (prefixMax f n acc) := by
  induction n generalizing acc with
  | zero => omega
  | succ m ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | inl heq =>
      rw [heq]
      exact qrat_le_trans (qrat_le_max_left (f m) acc) (prefixMax_ge_acc f m (qratMax (f m) acc))
    | inr hlt =>
      exact ih (qratMax (f m) acc) hlt

private theorem prefixMax_le_of_bound (f : Nat → QRat) (n : Nat) (acc M : QRat)
    (hacc : QRat.le acc M) (hf : ∀ k, k < n → QRat.le (f k) M) :
    QRat.le (prefixMax f n acc) M := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ m ih =>
    exact ih (qratMax (f m) acc) (qrat_max_le (hf m (Nat.lt_succ_self m)) hacc)
      (fun k hk => hf k (Nat.lt_trans hk (Nat.lt_succ_self m)))

private def evMaxNormSq (r : EvConstRaw) : QRat :=
  prefixMax (fun n => qcNormSq (r.seq n)) r.bound (qcNormSq r.limit)

private theorem evMaxNormSq_ge (r : EvConstRaw) (n : Nat) :
    QRat.le (qcNormSq (r.seq n)) (evMaxNormSq r) := by
  unfold evMaxNormSq
  cases Nat.lt_or_ge n r.bound with
  | inl hlt => exact prefixMax_ge_lt (fun k => qcNormSq (r.seq k)) r.bound (qcNormSq r.limit) hlt
  | inr hge =>
    rw [r.is_const n hge]
    exact prefixMax_ge_acc (fun k => qcNormSq (r.seq k)) r.bound (qcNormSq r.limit)

private theorem evMaxNormSq_le (r : EvConstRaw) (M : QRat)
    (h : ∀ n, QRat.le (qcNormSq (r.seq n)) M) :
    QRat.le (evMaxNormSq r) M := by
  unfold evMaxNormSq
  apply prefixMax_le_of_bound
  · rw [← r.is_const r.bound (Nat.le_refl _)]
    exact h r.bound
  · intro k _
    exact h k

private theorem evMaxNormSq_equiv {r s : EvConstRaw} (h : EvConstRaw.equiv r s) :
    evMaxNormSq r = evMaxNormSq s := by
  apply qrat_le_antisymm
  · exact evMaxNormSq_le r (evMaxNormSq s) (fun n => by rw [h n]; exact evMaxNormSq_ge s n)
  · exact evMaxNormSq_le s (evMaxNormSq r) (fun n => by rw [← h n]; exact evMaxNormSq_ge r n)

private def evZeroRaw : EvConstRaw where
  seq := fun _ => QComplex.zero
  bound := 0
  limit := QComplex.zero
  is_const := fun _ _ => rfl

private def evOneRaw : EvConstRaw where
  seq := fun _ => QComplex.one
  bound := 0
  limit := QComplex.one
  is_const := fun _ _ => rfl

private def evAddRaw (r s : EvConstRaw) : EvConstRaw where
  seq := fun n => QComplex.add (r.seq n) (s.seq n)
  bound := Nat.max r.bound s.bound
  limit := QComplex.add r.limit s.limit
  is_const := fun n hn => by
    rw [r.is_const n (Nat.le_trans (Nat.le_max_left _ _) hn),
        s.is_const n (Nat.le_trans (Nat.le_max_right _ _) hn)]

private def evNegRaw (r : EvConstRaw) : EvConstRaw where
  seq := fun n => qcNeg (r.seq n)
  bound := r.bound
  limit := qcNeg r.limit
  is_const := fun n hn => congrArg qcNeg (r.is_const n hn)

private def evSmulRaw (c : QComplex) (r : EvConstRaw) : EvConstRaw where
  seq := fun n => QComplex.mul c (r.seq n)
  bound := r.bound
  limit := QComplex.mul c r.limit
  is_const := fun n hn => congrArg (QComplex.mul c) (r.is_const n hn)

private def evMulRaw (r s : EvConstRaw) : EvConstRaw where
  seq := fun n => QComplex.mul (r.seq n) (s.seq n)
  bound := Nat.max r.bound s.bound
  limit := QComplex.mul r.limit s.limit
  is_const := fun n hn => by
    rw [r.is_const n (Nat.le_trans (Nat.le_max_left _ _) hn),
        s.is_const n (Nat.le_trans (Nat.le_max_right _ _) hn)]

private def evStarRaw (r : EvConstRaw) : EvConstRaw where
  seq := fun n => QComplex.conj (r.seq n)
  bound := r.bound
  limit := QComplex.conj r.limit
  is_const := fun n hn => congrArg QComplex.conj (r.is_const n hn)

private def evConstAlg : CStarAlg where
  Carrier := EvConstCarrier
  zero := Quotient.mk evConstSetoid evZeroRaw
  one := Quotient.mk evConstSetoid evOneRaw
  add := fun f g => Quotient.liftOn₂ f g
    (fun r s => Quotient.mk evConstSetoid (evAddRaw r s))
    fun _ _ _ _ h1 h2 => Quotient.sound fun n => by
      change QComplex.add _ _ = QComplex.add _ _
      rw [h1 n, h2 n]
  neg := fun f => Quotient.liftOn f
    (fun r => Quotient.mk evConstSetoid (evNegRaw r))
    fun _ _ h => Quotient.sound fun n => congrArg qcNeg (h n)
  smul := fun c f => Quotient.liftOn f
    (fun r => Quotient.mk evConstSetoid (evSmulRaw c r))
    fun _ _ h => Quotient.sound fun n => congrArg (QComplex.mul c) (h n)
  mul := fun f g => Quotient.liftOn₂ f g
    (fun r s => Quotient.mk evConstSetoid (evMulRaw r s))
    fun _ _ _ _ h1 h2 => Quotient.sound fun n => by
      change QComplex.mul _ _ = QComplex.mul _ _
      rw [h1 n, h2 n]
  star := fun f => Quotient.liftOn f
    (fun r => Quotient.mk evConstSetoid (evStarRaw r))
    fun _ _ h => Quotient.sound fun n => congrArg QComplex.conj (h n)
  IsPos := fun f => ∀ n, (EvConstCarrier.eval f n).im = QRat.zero ∧
    QRat.le QRat.zero (EvConstCarrier.eval f n).re
  normSq := fun f => Quotient.liftOn f evMaxNormSq fun _ _ h => evMaxNormSq_equiv h
  add_assoc := fun f g h => Quotient.inductionOn₃ f g h fun r s t =>
    Quotient.sound fun n => qc_add_assoc (r.seq n) (s.seq n) (t.seq n)
  add_comm := fun f g => Quotient.inductionOn₂ f g fun r s =>
    Quotient.sound fun n => qc_add_comm (r.seq n) (s.seq n)
  zero_add := fun f => Quotient.inductionOn f fun r =>
    Quotient.sound fun n => qc_zero_add (r.seq n)
  add_neg := fun f => Quotient.inductionOn f fun r =>
    Quotient.sound fun n => qc_add_neg (r.seq n)
  mul_assoc := fun f g h => Quotient.inductionOn₃ f g h fun r s t =>
    Quotient.sound fun n => qc_mul_assoc (r.seq n) (s.seq n) (t.seq n)
  one_mul := fun f => Quotient.inductionOn f fun r =>
    Quotient.sound fun n => qc_one_mul (r.seq n)
  mul_one := fun f => Quotient.inductionOn f fun r =>
    Quotient.sound fun n => qc_mul_one (r.seq n)
  left_distrib := fun f g h => Quotient.inductionOn₃ f g h fun r s t =>
    Quotient.sound fun n => qc_left_distrib (r.seq n) (s.seq n) (t.seq n)
  right_distrib := fun f g h => Quotient.inductionOn₃ f g h fun r s t =>
    Quotient.sound fun n => qc_right_distrib (r.seq n) (s.seq n) (t.seq n)
  smul_one := fun f => Quotient.inductionOn f fun r =>
    Quotient.sound fun n => qc_one_mul (r.seq n)
  smul_add := fun c f g => Quotient.inductionOn₂ f g fun r s =>
    Quotient.sound fun n => qc_left_distrib c (r.seq n) (s.seq n)
  add_smul := fun c d f => Quotient.inductionOn f fun r =>
    Quotient.sound fun n => qc_right_distrib c d (r.seq n)
  smul_mul_assoc := fun c d f => Quotient.inductionOn f fun r =>
    Quotient.sound fun n => qc_mul_assoc c d (r.seq n)
  smul_mul_left := fun c f g => Quotient.inductionOn₂ f g fun r s =>
    Quotient.sound fun n => qc_mul_assoc c (r.seq n) (s.seq n)
  smul_mul_right := fun c f g => Quotient.inductionOn₂ f g fun r s =>
    Quotient.sound fun n => by
      change QComplex.mul (r.seq n) (QComplex.mul c (s.seq n)) =
        QComplex.mul c (QComplex.mul (r.seq n) (s.seq n))
      rw [← qc_mul_assoc, qc_mul_comm (r.seq n) c, qc_mul_assoc]
  star_invol := fun f => Quotient.inductionOn f fun r =>
    Quotient.sound fun n => qc_conj_conj (r.seq n)
  star_add := fun f g => Quotient.inductionOn₂ f g fun r s =>
    Quotient.sound fun n => qc_conj_add (r.seq n) (s.seq n)
  star_smul := fun c f => Quotient.inductionOn f fun r =>
    Quotient.sound fun n => qc_conj_mul c (r.seq n)
  star_mul := fun f g => Quotient.inductionOn₂ f g fun r s =>
    Quotient.sound fun n => by
      change QComplex.conj (QComplex.mul (r.seq n) (s.seq n)) =
        QComplex.mul (QComplex.conj (s.seq n)) (QComplex.conj (r.seq n))
      rw [qc_conj_mul, qc_mul_comm]
  star_one := Quotient.sound fun _ => qc_conj_ofRat QRat.one
  pos_star_mul := fun f => Quotient.inductionOn f fun r n => by
    change (QComplex.mul (QComplex.conj (r.seq n)) (r.seq n)).im = QRat.zero ∧
      QRat.le QRat.zero (QComplex.mul (QComplex.conj (r.seq n)) (r.seq n)).re
    rw [qc_mul_conj_self]
    exact ⟨rfl, qc_normSq_nonneg (r.seq n)⟩
  pos_add := fun f g hf hg => Quotient.inductionOn₂ f g (fun r s hf' hg' n => by
    have ⟨hri, hrr⟩ := hf' n
    have ⟨hsi, hsr⟩ := hg' n
    change (r.seq n).im = QRat.zero at hri
    change (s.seq n).im = QRat.zero at hsi
    change QRat.le QRat.zero (r.seq n).re at hrr
    change QRat.le QRat.zero (s.seq n).re at hsr
    refine ⟨?_, ?_⟩
    · change QRat.add (r.seq n).im (s.seq n).im = QRat.zero
      rw [hri, hsi, qrat_add_zero]
    · change QRat.le QRat.zero (QRat.add (r.seq n).re (s.seq n).re)
      have h := qrat_add_le_add hrr hsr
      rw [qrat_add_zero] at h; exact h) hf hg
  pos_smul := fun c f hc hf => Quotient.inductionOn f (fun r hf' n => by
    have ⟨hri, hrr⟩ := hf' n
    change (r.seq n).im = QRat.zero at hri
    change QRat.le QRat.zero (r.seq n).re at hrr
    refine ⟨?_, ?_⟩
    · change QRat.add (QRat.mul c (r.seq n).im) (QRat.mul QRat.zero (r.seq n).re) = QRat.zero
      rw [hri, qrat_mul_zero, qrat_zero_mul, qrat_add_zero]
    · change QRat.le QRat.zero (QRat.add (QRat.mul c (r.seq n).re)
        (QRat.neg (QRat.mul QRat.zero (r.seq n).im)))
      rw [qrat_zero_mul, qrat_neg_zero, qrat_add_zero]
      exact qrat_mul_nonneg hc hrr) hf
  pos_conj := fun f g hf => Quotient.inductionOn₂ f g (fun r s hf' n => by
    have ⟨hri, hrr⟩ := hf' n
    change (r.seq n).im = QRat.zero at hri
    change QRat.le QRat.zero (r.seq n).re at hrr
    have heq : QComplex.mul (QComplex.mul (QComplex.conj (s.seq n)) (r.seq n)) (s.seq n) =
        QComplex.mul (QComplex.ofRat (qcNormSq (s.seq n))) (r.seq n) := by
      rw [qc_mul_assoc, qc_mul_comm (r.seq n) (s.seq n), ← qc_mul_assoc, qc_mul_conj_self]
    change (QComplex.mul (QComplex.mul (QComplex.conj (s.seq n)) (r.seq n)) (s.seq n)).im = QRat.zero ∧
      QRat.le QRat.zero (QComplex.mul (QComplex.mul (QComplex.conj (s.seq n)) (r.seq n)) (s.seq n)).re
    rw [heq]
    refine ⟨?_, ?_⟩
    · change QRat.add (QRat.mul (qcNormSq (s.seq n)) (r.seq n).im) (QRat.mul QRat.zero _) = QRat.zero
      rw [hri, qrat_mul_zero, qrat_zero_mul, qrat_add_zero]
    · change QRat.le QRat.zero (QRat.add (QRat.mul (qcNormSq (s.seq n)) (r.seq n).re)
        (QRat.neg (QRat.mul QRat.zero _)))
      rw [qrat_zero_mul, qrat_neg_zero, qrat_add_zero]
      exact qrat_mul_nonneg (qc_normSq_nonneg (s.seq n)) hrr) hf
  normSq_nonneg := fun f => Quotient.inductionOn f fun r =>
    qrat_le_trans (qc_normSq_nonneg (r.seq 0)) (evMaxNormSq_ge r 0)
  normSq_zero_iff := fun f => Quotient.inductionOn f fun r =>
    ⟨fun h => Quotient.sound fun n => by
      change evMaxNormSq r = QRat.zero at h
      have hle := evMaxNormSq_ge r n
      rw [h] at hle
      exact qc_normSq_eq_zero (qrat_le_antisymm hle (qc_normSq_nonneg (r.seq n))),
     fun h => by
      change evMaxNormSq r = QRat.zero
      have h' : evMaxNormSq r = evMaxNormSq evZeroRaw :=
        evMaxNormSq_equiv (Quotient.exact h)
      rw [h']
      change QRat.add (QRat.mul QRat.zero QRat.zero) (QRat.mul QRat.zero QRat.zero) = QRat.zero
      rw [qrat_zero_mul, qrat_add_zero]⟩
  normSq_star := fun f => Quotient.inductionOn f fun r => by
    apply qrat_le_antisymm
    · exact evMaxNormSq_le (evStarRaw r) (evMaxNormSq r) fun n => by
        change QRat.le (qcNormSq (QComplex.conj (r.seq n))) (evMaxNormSq r)
        rw [qc_normSq_conj]; exact evMaxNormSq_ge r n
    · exact evMaxNormSq_le r (evMaxNormSq (evStarRaw r)) fun n => by
        have h := evMaxNormSq_ge (evStarRaw r) n
        change QRat.le (qcNormSq (QComplex.conj (r.seq n))) _ at h
        rw [qc_normSq_conj] at h; exact h
  normSq_mul_le := fun f g => Quotient.inductionOn₂ f g fun r s => by
    exact evMaxNormSq_le (evMulRaw r s) (QRat.mul (evMaxNormSq r) (evMaxNormSq s)) fun n => by
      change QRat.le (qcNormSq (QComplex.mul (r.seq n) (s.seq n))) _
      rw [qc_normSq_mul]
      exact qrat_le_trans
        (qrat_mul_le_mul_of_nonneg_right (qc_normSq_nonneg (s.seq n)) (evMaxNormSq_ge r n))
        (qrat_mul_le_mul_of_nonneg_left
          (qrat_le_trans (qc_normSq_nonneg (r.seq 0)) (evMaxNormSq_ge r 0))
          (evMaxNormSq_ge s n))
  normSq_cstar := fun f => Quotient.inductionOn f fun r => by
    have hnonneg : QRat.le QRat.zero (evMaxNormSq r) :=
      qrat_le_trans (qc_normSq_nonneg (r.seq 0)) (evMaxNormSq_ge r 0)
    apply qrat_le_antisymm
    · exact evMaxNormSq_le (evMulRaw (evStarRaw r) r) (QRat.mul (evMaxNormSq r) (evMaxNormSq r)) fun n => by
        change QRat.le (qcNormSq (QComplex.mul (QComplex.conj (r.seq n)) (r.seq n))) _
        rw [qc_normSq_mul, qc_normSq_conj]
        exact qrat_le_trans
          (qrat_mul_le_mul_of_nonneg_right (qc_normSq_nonneg (r.seq n)) (evMaxNormSq_ge r n))
          (qrat_mul_le_mul_of_nonneg_left hnonneg (evMaxNormSq_ge r n))
    · have hle_n : ∀ n, QRat.le (QRat.mul (qcNormSq (r.seq n)) (qcNormSq (r.seq n)))
          (evMaxNormSq (evMulRaw (evStarRaw r) r)) := fun n => by
        have h := evMaxNormSq_ge (evMulRaw (evStarRaw r) r) n
        change QRat.le (qcNormSq (QComplex.mul (QComplex.conj (r.seq n)) (r.seq n))) _ at h
        rw [qc_normSq_mul, qc_normSq_conj] at h
        exact h
      have hmem : ∀ (g : Nat → QRat) (m : Nat) (acc : QRat),
          prefixMax g m acc = acc ∨ ∃ k, k < m ∧ prefixMax g m acc = g k := by
        intro g m
        induction m with
        | zero => intro acc; exact Or.inl rfl
        | succ k ih =>
          intro acc
          cases ih (qratMax (g k) acc) with
          | inl h =>
            change prefixMax g k (qratMax (g k) acc) = acc ∨
              ∃ j, j < k + 1 ∧ prefixMax g k (qratMax (g k) acc) = g j
            rw [h]
            unfold qratMax
            cases qratDecLe (g k) acc with
            | isTrue _ => exact Or.inl rfl
            | isFalse _ => exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
          | inr h =>
            obtain ⟨j, hjk, hj⟩ := h
            exact Or.inr ⟨j, Nat.lt_trans hjk (Nat.lt_succ_self k), hj⟩
      cases hmem (fun n => qcNormSq (r.seq n)) r.bound (qcNormSq r.limit) with
      | inl heq =>
        change QRat.le (QRat.mul (evMaxNormSq r) (evMaxNormSq r)) _
        unfold evMaxNormSq
        rw [heq, ← r.is_const r.bound (Nat.le_refl _)]
        exact hle_n r.bound
      | inr hex =>
        obtain ⟨k, _, hk⟩ := hex
        change QRat.le (QRat.mul (evMaxNormSq r) (evMaxNormSq r)) _
        unfold evMaxNormSq
        rw [hk]
        exact hle_n k
  star_mul_le_normSq := fun f => Quotient.inductionOn f fun r n => by
    change (QComplex.add (QComplex.mul (QComplex.ofRat (evMaxNormSq r)) QComplex.one)
        (qcNeg (QComplex.mul (QComplex.conj (r.seq n)) (r.seq n)))).im = QRat.zero ∧
      QRat.le QRat.zero (QComplex.add (QComplex.mul (QComplex.ofRat (evMaxNormSq r)) QComplex.one)
        (qcNeg (QComplex.mul (QComplex.conj (r.seq n)) (r.seq n)))).re
    rw [qc_mul_one, qc_mul_conj_self]
    refine ⟨?_, ?_⟩
    · change QRat.add QRat.zero (QRat.neg QRat.zero) = QRat.zero
      rw [qrat_neg_zero, qrat_add_zero]
    · exact qrat_sub_nonneg_of_le (evMaxNormSq_ge r n)
  pos_upper_bound := fun f hf => Quotient.inductionOn f (fun r hf' => by
    let C := prefixMax (fun n => (r.seq n).re) r.bound r.limit.re
    have hC_ge : ∀ n, QRat.le (r.seq n).re C := fun n => by
      cases Nat.lt_or_ge n r.bound with
      | inl hlt => exact prefixMax_ge_lt (fun k => (r.seq k).re) r.bound r.limit.re hlt
      | inr hge =>
        rw [r.is_const n hge]
        exact prefixMax_ge_acc (fun k => (r.seq k).re) r.bound r.limit.re
    refine ⟨C, qrat_le_trans (hf' 0).2 (hC_ge 0), fun n => ?_⟩
    change (QComplex.add (QComplex.mul (QComplex.ofRat C) QComplex.one) (qcNeg (r.seq n))).im = QRat.zero ∧
      QRat.le QRat.zero (QComplex.add (QComplex.mul (QComplex.ofRat C) QComplex.one) (qcNeg (r.seq n))).re
    rw [qc_mul_one]
    refine ⟨?_, ?_⟩
    · change QRat.add QRat.zero (QRat.neg (r.seq n).im) = QRat.zero
      have hni : (r.seq n).im = QRat.zero := (hf' n).1
      rw [hni, qrat_neg_zero, qrat_add_zero]
    · exact qrat_sub_nonneg_of_le (hC_ge n)) hf

private def evConstChar0 : Character evConstAlg where
  eval := fun f => EvConstCarrier.eval f 0
  map_add := fun f g => Quotient.inductionOn₂ f g fun _ _ => rfl
  map_smul := fun _ f => Quotient.inductionOn f fun _ => rfl
  map_one := rfl
  map_star := fun f => Quotient.inductionOn f fun _ => rfl
  pos_im := fun _ hf => (hf 0).1
  pos_re := fun _ hf => (hf 0).2
  map_mul := fun f g => Quotient.inductionOn₂ f g fun _ _ => rfl

private theorem pow2Nat_pos : ∀ k, 0 < pow2Nat k
  | 0 => Nat.zero_lt_one
  | k + 1 => Nat.mul_pos (Nat.succ_pos 1) (pow2Nat_pos k)

private theorem invPow2_pos (n : Nat) : QRat.lt QRat.zero (invPow2 n) := by
  unfold invPow2
  refine ⟨?_, ?_⟩
  · change (0 : Int) * Int.ofNat (pow2Nat n) ≤ 1 * Int.ofNat 1
    rw [Int.zero_mul]; decide
  · intro h
    have h' := (qrat_eq_iff Nat.zero_lt_one (pow2Nat_pos n)).mp h
    change (0 : Int) * Int.ofNat (pow2Nat n) = 1 * Int.ofNat 1 at h'
    rw [Int.zero_mul] at h'
    exact absurd h' (by decide)

private theorem invPow2_double (n : Nat) :
    QRat.add (invPow2 (n + 1)) (invPow2 (n + 1)) = invPow2 n := by
  unfold invPow2
  apply qrat_mk_eq
  change (1 * Int.ofNat (pow2Nat (n + 1)) + 1 * Int.ofNat (pow2Nat (n + 1))) * Int.ofNat (pow2Nat n) =
    1 * Int.ofNat (pow2Nat (n + 1) * pow2Nat (n + 1))
  have hp : pow2Nat (n + 1) = 2 * pow2Nat n := rfl
  rw [hp, Int.one_mul, Int.one_mul]
  change Int.ofNat ((2 * pow2Nat n + 2 * pow2Nat n) * pow2Nat n) =
    Int.ofNat (2 * pow2Nat n * (2 * pow2Nat n))
  apply congrArg Int.ofNat
  rw [← Nat.add_mul, Nat.mul_assoc (2 + 2), Nat.mul_assoc 2,
      ← Nat.mul_assoc (pow2Nat n) 2, Nat.mul_comm (pow2Nat n) 2,
      Nat.mul_assoc 2, ← Nat.mul_assoc 2 2]

private theorem evConstTraceVal_shift (r : EvConstRaw) :
    ∀ d : Nat,
      QComplex.add (weightedPrefixSum r.seq (r.bound + d))
        (QComplex.mul (QComplex.ofRat (invPow2 (r.bound + d))) r.limit) =
      EvConstTraceVal r
  | 0 => rfl
  | d + 1 => by
    change QComplex.add
        (QComplex.add (weightedPrefixSum r.seq (r.bound + d))
          (QComplex.mul (QComplex.ofRat (invPow2 (r.bound + d + 1))) (r.seq (r.bound + d))))
        (QComplex.mul (QComplex.ofRat (invPow2 (r.bound + d + 1))) r.limit) =
      EvConstTraceVal r
    rw [r.is_const (r.bound + d) (Nat.le_add_right _ _), qc_add_assoc,
        ← qc_right_distrib, ← qc_ofRat_add, invPow2_double]
    exact evConstTraceVal_shift r d

private theorem evConstTraceVal_at (r : EvConstRaw) {N : Nat} (hN : r.bound ≤ N) :
    QComplex.add (weightedPrefixSum r.seq N) (QComplex.mul (QComplex.ofRat (invPow2 N)) r.limit) =
      EvConstTraceVal r := by
  have hd : r.bound + (N - r.bound) = N := Nat.add_sub_of_le hN
  rw [← hd]
  exact evConstTraceVal_shift r (N - r.bound)

private theorem weightedPrefixSum_congr {f g : Nat → QComplex} (h : ∀ n, f n = g n) :
    ∀ N, weightedPrefixSum f N = weightedPrefixSum g N
  | 0 => rfl
  | N + 1 => by
    change QComplex.add (weightedPrefixSum f N) (QComplex.mul _ (f N)) =
      QComplex.add (weightedPrefixSum g N) (QComplex.mul _ (g N))
    rw [weightedPrefixSum_congr h N, h N]

private theorem weightedPrefixSum_add (f g : Nat → QComplex) :
    ∀ N, weightedPrefixSum (fun n => QComplex.add (f n) (g n)) N =
      QComplex.add (weightedPrefixSum f N) (weightedPrefixSum g N)
  | 0 => (qc_add_zero QComplex.zero).symm
  | N + 1 => by
    change QComplex.add (weightedPrefixSum (fun n => QComplex.add (f n) (g n)) N)
        (QComplex.mul _ (QComplex.add (f N) (g N))) =
      QComplex.add (QComplex.add (weightedPrefixSum f N) (QComplex.mul _ (f N)))
        (QComplex.add (weightedPrefixSum g N) (QComplex.mul _ (g N)))
    rw [weightedPrefixSum_add f g N, qc_left_distrib,
        qc_add_assoc, ← qc_add_assoc (weightedPrefixSum g N),
        qc_add_comm (weightedPrefixSum g N) (QComplex.mul _ (f N)),
        qc_add_assoc, qc_add_assoc]

private theorem weightedPrefixSum_smul (c : QComplex) (f : Nat → QComplex) :
    ∀ N, weightedPrefixSum (fun n => QComplex.mul c (f n)) N =
      QComplex.mul c (weightedPrefixSum f N)
  | 0 => (qc_mul_zero c).symm
  | N + 1 => by
    change QComplex.add (weightedPrefixSum (fun n => QComplex.mul c (f n)) N)
        (QComplex.mul (QComplex.ofRat (invPow2 (N + 1))) (QComplex.mul c (f N))) =
      QComplex.mul c (QComplex.add (weightedPrefixSum f N)
        (QComplex.mul (QComplex.ofRat (invPow2 (N + 1))) (f N)))
    rw [weightedPrefixSum_smul c f N, qc_left_distrib,
        ← qc_mul_assoc, qc_mul_comm (QComplex.ofRat _) c, qc_mul_assoc]

private theorem weightedPrefixSum_conj (f : Nat → QComplex) :
    ∀ N, weightedPrefixSum (fun n => QComplex.conj (f n)) N =
      QComplex.conj (weightedPrefixSum f N)
  | 0 => (qc_conj_ofRat QRat.zero).symm
  | N + 1 => by
    change QComplex.add (weightedPrefixSum (fun n => QComplex.conj (f n)) N)
        (QComplex.mul (QComplex.ofRat (invPow2 (N + 1))) (QComplex.conj (f N))) =
      QComplex.conj (QComplex.add (weightedPrefixSum f N)
        (QComplex.mul (QComplex.ofRat (invPow2 (N + 1))) (f N)))
    rw [weightedPrefixSum_conj f N, qc_conj_add, qc_conj_mul, qc_conj_ofRat]

private theorem weightedPrefixSum_pos (f : Nat → QComplex)
    (hf : ∀ n, (f n).im = QRat.zero ∧ QRat.le QRat.zero (f n).re) :
    ∀ N, (weightedPrefixSum f N).im = QRat.zero ∧ QRat.le QRat.zero (weightedPrefixSum f N).re
  | 0 => ⟨rfl, qrat_le_refl QRat.zero⟩
  | N + 1 => by
    obtain ⟨h1i, h1r⟩ := weightedPrefixSum_pos f hf N
    obtain ⟨h2i, h2r⟩ := hf N
    refine ⟨?_, ?_⟩
    · change QRat.add (weightedPrefixSum f N).im
        (QRat.add (QRat.mul (invPow2 (N + 1)) (f N).im) (QRat.mul QRat.zero _)) = QRat.zero
      rw [h1i, h2i, qrat_mul_zero, qrat_zero_mul, qrat_add_zero, qrat_add_zero]
    · change QRat.le QRat.zero (QRat.add (weightedPrefixSum f N).re
        (QRat.add (QRat.mul (invPow2 (N + 1)) (f N).re) (QRat.neg (QRat.mul QRat.zero _))))
      rw [qrat_zero_mul, qrat_neg_zero, qrat_add_zero]
      have h := qrat_add_le_add h1r (qrat_mul_nonneg (invPow2_pos (N + 1)).1 h2r)
      rw [qrat_add_zero] at h; exact h

private theorem evConstTraceVal_equiv {r s : EvConstRaw} (h : EvConstRaw.equiv r s) :
    EvConstTraceVal r = EvConstTraceVal s := by
  let N := Nat.max r.bound s.bound
  have hlim : r.limit = s.limit := by
    rw [← r.is_const N (Nat.le_max_left _ _), ← s.is_const N (Nat.le_max_right _ _)]
    exact h N
  rw [← evConstTraceVal_at r (Nat.le_max_left r.bound s.bound),
      ← evConstTraceVal_at s (Nat.le_max_right r.bound s.bound),
      weightedPrefixSum_congr h N, hlim]

private def evConstTrace : State evConstAlg where
  eval := fun f => Quotient.liftOn f EvConstTraceVal fun _ _ h => evConstTraceVal_equiv h
  map_add := fun f g => Quotient.inductionOn₂ f g fun r s => by
    let N := Nat.max r.bound s.bound
    change EvConstTraceVal (evAddRaw r s) = QComplex.add (EvConstTraceVal r) (EvConstTraceVal s)
    rw [← evConstTraceVal_at r (Nat.le_max_left r.bound s.bound),
        ← evConstTraceVal_at s (Nat.le_max_right r.bound s.bound)]
    unfold EvConstTraceVal evAddRaw
    dsimp only
    rw [weightedPrefixSum_add, qc_left_distrib,
        qc_add_assoc, ← qc_add_assoc (weightedPrefixSum s.seq N),
        qc_add_comm (weightedPrefixSum s.seq N) (QComplex.mul (QComplex.ofRat (invPow2 N)) r.limit),
        qc_add_assoc, qc_add_assoc]
  map_smul := fun c f => Quotient.inductionOn f fun r => by
    change EvConstTraceVal (evSmulRaw c r) = QComplex.mul c (EvConstTraceVal r)
    unfold EvConstTraceVal evSmulRaw
    dsimp only
    rw [weightedPrefixSum_smul, qc_left_distrib,
        ← qc_mul_assoc, qc_mul_comm (QComplex.ofRat _) c, qc_mul_assoc]
  map_one := by
    change QComplex.add QComplex.zero (QComplex.mul (QComplex.ofRat (invPow2 0)) QComplex.one) = QComplex.one
    rw [qc_zero_add, qc_mul_one]; rfl
  map_star := fun f => Quotient.inductionOn f fun r => by
    change EvConstTraceVal (evStarRaw r) = QComplex.conj (EvConstTraceVal r)
    unfold EvConstTraceVal evStarRaw
    dsimp only
    rw [weightedPrefixSum_conj, qc_conj_add, qc_conj_mul, qc_conj_ofRat]
  pos_im := fun f hf => Quotient.inductionOn f (fun r hf' => by
    have hpre := (weightedPrefixSum_pos r.seq hf' r.bound).1
    have hlim : (r.seq r.bound).im = QRat.zero := (hf' r.bound).1
    rw [r.is_const r.bound (Nat.le_refl _)] at hlim
    change QRat.add (weightedPrefixSum r.seq r.bound).im
      (QRat.add (QRat.mul (invPow2 r.bound) r.limit.im) (QRat.mul QRat.zero _)) = QRat.zero
    rw [hpre, hlim, qrat_mul_zero, qrat_zero_mul, qrat_add_zero, qrat_add_zero]) hf
  pos_re := fun f hf => Quotient.inductionOn f (fun r hf' => by
    have hpre := (weightedPrefixSum_pos r.seq hf' r.bound).2
    have hlim : QRat.le QRat.zero (r.seq r.bound).re := (hf' r.bound).2
    rw [r.is_const r.bound (Nat.le_refl _)] at hlim
    change QRat.le QRat.zero (QRat.add (weightedPrefixSum r.seq r.bound).re
      (QRat.add (QRat.mul (invPow2 r.bound) r.limit.re) (QRat.neg (QRat.mul QRat.zero _))))
    rw [qrat_zero_mul, qrat_neg_zero, qrat_add_zero]
    have h := qrat_add_le_add hpre (qrat_mul_nonneg (invPow2_pos r.bound).1 hlim)
    rw [qrat_add_zero] at h; exact h) hf

private theorem evConstTrace_tracial : IsTracial evConstTrace := by
  intro f g
  refine Quotient.inductionOn₂ f g fun r s => ?_
  apply evConstTraceVal_equiv
  intro n
  exact qc_mul_comm (r.seq n) (s.seq n)

private theorem evConstTrace_faithful : IsFaithful evConstTrace := by
  intro f hf
  refine Quotient.inductionOn f (fun r hf' => ?_) hf
  apply Quotient.sound
  intro n
  have hpos_seq : ∀ k, (QComplex.mul (QComplex.conj (r.seq k)) (r.seq k)).im = QRat.zero ∧
      QRat.le QRat.zero (QComplex.mul (QComplex.conj (r.seq k)) (r.seq k)).re := fun k => by
    rw [qc_mul_conj_self]; exact ⟨rfl, qc_normSq_nonneg (r.seq k)⟩
  let g : Nat → QComplex := fun k => QComplex.mul (QComplex.conj (r.seq k)) (r.seq k)
  let N := Nat.max r.bound (n + 1)
  have htr : QComplex.add (weightedPrefixSum g N)
      (QComplex.mul (QComplex.ofRat (invPow2 N)) (QComplex.mul (QComplex.conj r.limit) r.limit)) =
      QComplex.zero := by
    have h1 := evConstTraceVal_at (evMulRaw (evStarRaw r) r) (N := N) (by
      change Nat.max r.bound r.bound ≤ Nat.max r.bound (n + 1)
      unfold Nat.max
      omega)
    exact h1.trans hf'
  have hpre_zero : (weightedPrefixSum g N).re = QRat.zero := by
    have hre := congrArg QComplex.re htr
    change QRat.add (weightedPrefixSum g N).re
      (QRat.add (QRat.mul (invPow2 N) (QComplex.mul (QComplex.conj r.limit) r.limit).re)
        (QRat.neg (QRat.mul QRat.zero _))) = QRat.zero at hre
    rw [qrat_zero_mul, qrat_neg_zero, qrat_add_zero, qc_mul_conj_self] at hre
    change QRat.add (weightedPrefixSum g N).re (QRat.mul (invPow2 N) (qcNormSq r.limit)) = QRat.zero at hre
    have htail_nn : QRat.le QRat.zero (QRat.mul (invPow2 N) (qcNormSq r.limit)) :=
      qrat_mul_nonneg (invPow2_pos N).1 (qc_normSq_nonneg r.limit)
    have hpre_nn := (weightedPrefixSum_pos g hpos_seq N).2
    have hle : QRat.le (weightedPrefixSum g N).re QRat.zero := by
      have h := qrat_add_le_add_left (weightedPrefixSum g N).re htail_nn
      rw [qrat_add_zero, hre] at h; exact h
    exact qrat_le_antisymm hle hpre_nn
  have hterm_zero : ∀ M, (weightedPrefixSum g M).re = QRat.zero → ∀ k, k < M → (g k).re = QRat.zero := by
    intro M
    induction M with
    | zero => intro _ _ hk; omega
    | succ m ih =>
      intro hm k hk
      change QRat.add (weightedPrefixSum g m).re
        (QRat.add (QRat.mul (invPow2 (m + 1)) (g m).re) (QRat.neg (QRat.mul QRat.zero _))) = QRat.zero at hm
      rw [qrat_zero_mul, qrat_neg_zero, qrat_add_zero] at hm
      have h1nn := (weightedPrefixSum_pos g hpos_seq m).2
      have h2nn := qrat_mul_nonneg (invPow2_pos (m + 1)).1 (hpos_seq m).2
      have h1le : QRat.le (weightedPrefixSum g m).re QRat.zero := by
        have h := qrat_add_le_add_left (weightedPrefixSum g m).re h2nn
        rw [qrat_add_zero, hm] at h; exact h
      have h1eq : (weightedPrefixSum g m).re = QRat.zero := qrat_le_antisymm h1le h1nn
      rw [h1eq, qrat_zero_add] at hm
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
      | inl heq =>
        rw [heq]
        have hinv := congrArg (QRat.mul (qratInv (invPow2 (m + 1)))) hm
        rw [← qrat_mul_assoc, qrat_inv_mul (fun h0 => (invPow2_pos (m + 1)).2 h0.symm),
            qrat_one_mul, qrat_mul_zero] at hinv
        exact hinv
      | inr hlt => exact ih h1eq k hlt
  have hgn := hterm_zero N hpre_zero n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_max_right _ _))
  unfold g at hgn
  rw [qc_mul_conj_self] at hgn
  exact qc_normSq_eq_zero hgn

private def deltaRaw (n : Nat) : EvConstRaw where
  seq := fun k => if k = n then QComplex.one else QComplex.zero
  bound := n + 1
  limit := QComplex.zero
  is_const := fun k hk => by
    have hne : k ≠ n := by omega
    simp only [hne, ite_false]

private theorem weightedPrefixSum_delta_lt (n : Nat) :
    ∀ m, m ≤ n → weightedPrefixSum (deltaRaw n).seq m = QComplex.zero
  | 0, _ => rfl
  | m + 1, hm => by
    change QComplex.add (weightedPrefixSum (deltaRaw n).seq m)
      (QComplex.mul _ (if m = n then QComplex.one else QComplex.zero)) = QComplex.zero
    have hne : m ≠ n := by omega
    simp only [hne, ite_false]
    rw [weightedPrefixSum_delta_lt n m (by omega), qc_mul_zero, qc_add_zero]

private theorem evConstTrace_delta (n : Nat) :
    evConstTrace.eval (Quotient.mk evConstSetoid (deltaRaw n)) =
      QComplex.ofRat (invPow2 (n + 1)) := by
  change QComplex.add (QComplex.add (weightedPrefixSum (deltaRaw n).seq n)
      (QComplex.mul (QComplex.ofRat (invPow2 (n + 1))) (if n = n then QComplex.one else QComplex.zero)))
      (QComplex.mul (QComplex.ofRat (invPow2 (n + 1))) QComplex.zero) = _
  simp only [ite_true]
  rw [weightedPrefixSum_delta_lt n n (Nat.le_refl _), qc_zero_add, qc_mul_one, qc_mul_zero, qc_add_zero]

private theorem evConstTrace_not_valid : ¬ StatePushforwardValid evConstAlg evConstTrace := by
  apply not_state_pushforward_valid_of_infOrthog (gnsAlg_is_gns evConstAlg evConstTrace)
  refine ⟨fun n => gnsAlgMk evConstAlg evConstTrace (Quotient.mk evConstSetoid (deltaRaw n)), ?_, ?_⟩
  · intro n
    have hmul : evConstAlg.mul (evConstAlg.star (Quotient.mk evConstSetoid (deltaRaw n)))
        (Quotient.mk evConstSetoid (deltaRaw n)) = Quotient.mk evConstSetoid (deltaRaw n) := by
      apply Quotient.sound
      intro k
      change QComplex.mul (QComplex.conj (if k = n then QComplex.one else QComplex.zero))
        (if k = n then QComplex.one else QComplex.zero) =
        if k = n then QComplex.one else QComplex.zero
      by_cases hkn : k = n
      · simp only [hkn, ite_true]
        have h1 : QComplex.conj QComplex.one = QComplex.one := qc_conj_ofRat QRat.one
        rw [h1, qc_one_mul]
      · simp only [hkn, ite_false]
        have h0 : QComplex.conj QComplex.zero = QComplex.zero := qc_conj_ofRat QRat.zero
        rw [h0, qc_zero_mul]
    have hinner : (gnsAlg evConstAlg evConstTrace).inner
        (gnsAlgMk evConstAlg evConstTrace (Quotient.mk evConstSetoid (deltaRaw n)))
        (gnsAlgMk evConstAlg evConstTrace (Quotient.mk evConstSetoid (deltaRaw n))) =
        QComplex.ofRat (invPow2 (n + 1)) := by
      have h1 := (gnsAlg_is_gns evConstAlg evConstTrace).2.2.2
        (Quotient.mk evConstSetoid (deltaRaw n)) (Quotient.mk evConstSetoid (deltaRaw n))
      rw [h1, hmul, evConstTrace_delta n]
    dsimp only
    rw [hinner]
    exact invPow2_pos (n + 1)
  · intro m n hmn
    have hmul : evConstAlg.mul (evConstAlg.star (Quotient.mk evConstSetoid (deltaRaw m)))
        (Quotient.mk evConstSetoid (deltaRaw n)) = evConstAlg.zero := by
      apply Quotient.sound
      intro k
      change QComplex.mul (QComplex.conj (if k = m then QComplex.one else QComplex.zero))
        (if k = n then QComplex.one else QComplex.zero) = QComplex.zero
      by_cases hkm : k = m
      · simp only [hkm, hmn, ite_true, ite_false, qc_mul_zero]
      · simp only [hkm, ite_false]
        have h0 : QComplex.conj QComplex.zero = QComplex.zero := qc_conj_ofRat QRat.zero
        rw [h0, qc_zero_mul]
    have h1 := (gnsAlg_is_gns evConstAlg evConstTrace).2.2.2
      (Quotient.mk evConstSetoid (deltaRaw m)) (Quotient.mk evConstSetoid (deltaRaw n))
    dsimp only
    rw [h1, hmul]
    have h0 := evConstTrace.map_smul QComplex.zero evConstAlg.zero
    rw [cs_zero_smul, qc_zero_mul] at h0
    exact h0

/-- Part (5): Concrete C*-algebra witness c₀⁺(ℕ). -/
private theorem part5_evConst_witness :
    ∃ (B : CStarAlg) (e : EvConstCarrier → B.Carrier) (eInv : B.Carrier → EvConstCarrier)
      (χ₀ : Character B) (τ : State B),
      (∀ f, eInv (e f) = f) ∧
      (∀ b, e (eInv b) = b) ∧
      (∀ f g n, EvConstCarrier.eval (eInv (B.add (e f) (e g))) n =
        QComplex.add (EvConstCarrier.eval f n) (EvConstCarrier.eval g n)) ∧
      (∀ f g n, EvConstCarrier.eval (eInv (B.mul (e f) (e g))) n =
        QComplex.mul (EvConstCarrier.eval f n) (EvConstCarrier.eval g n)) ∧
      (∀ f n, EvConstCarrier.eval (eInv (B.star (e f))) n =
        QComplex.conj (EvConstCarrier.eval f n)) ∧
      (∀ f, χ₀.eval (e f) = EvConstCarrier.eval f 0) ∧
      (∀ r : EvConstRaw, τ.eval (e (Quotient.mk evConstSetoid r)) = EvConstTraceVal r) ∧
      IsTracial τ ∧
      IsFaithful τ ∧
      StatePushforwardValid B χ₀.toState ∧
      ¬ StatePushforwardValid B τ :=
  ⟨evConstAlg, id, id, evConstChar0, evConstTrace,
   fun _ => rfl, fun _ => rfl,
   fun f g _ => Quotient.inductionOn₂ f g fun _ _ => rfl,
   fun f g _ => Quotient.inductionOn₂ f g fun _ _ => rfl,
   fun f _ => Quotient.inductionOn f fun _ => rfl,
   fun _ => rfl,
   fun _ => rfl,
   evConstTrace_tracial,
   evConstTrace_faithful,
   state_pushforward_valid_of_finSpan (gnsAlg_is_gns evConstAlg evConstChar0.toState)
     (character_gns_finSpan evConstAlg evConstChar0),
   evConstTrace_not_valid⟩

end OMA.S_mo_328397

theorem OMA.solution : type_of% @OMA.S_mo_328397.main :=
  ⟨OMA.S_mo_328397.part1_finDimRep_lift,
   OMA.S_mo_328397.part2_character_pushforward,
   OMA.S_mo_328397.part3_gns_tensor_equiv,
   fun _ _ L2 _ hgns =>
     ⟨OMA.S_mo_328397.state_pushforward_valid_of_finSpan hgns,
      OMA.S_mo_328397.not_state_pushforward_valid_of_infOrthog hgns,
      OMA.S_mo_328397.not_finSpan_and_infOrthog L2⟩,
   OMA.S_mo_328397.part5_evConst_witness⟩
