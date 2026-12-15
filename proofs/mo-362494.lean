import OMAStatements.S_mo_362494

namespace OMA.P_mo_362494

open OMA.S_mo_362494

/-! ### Section 1: Concrete Arithmetic on `RatQ`, `ℤ_{(p)}`, and `𝔽_p` -/

section ConcreteArith

private def ratInv (x : RatQ) : RatQ :=
  if x.num == 0 then ⟨0, 0⟩
  else if x.num > 0 then RatQ.mkReduced (x.den : Int) x.num.natAbs
  else RatQ.mkReduced (-(x.den : Int)) x.num.natAbs

private lemma den_pos (x : RatQ) : 0 < x.den := Nat.succ_pos x.denPred

private lemma qN (x : RatQ) : x.den ≠ 0 := Nat.succ_ne_zero x.denPred

private lemma zN (x : RatQ) : (x.den : Int) ≠ 0 := by
  intro h
  exact qN x (Int.ofNat.inj h)

private lemma qS {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 : (a - b) * c = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  cases Int.mul_eq_zero.mp h1 with
  | inl h2 => exact Int.sub_eq_zero.mp h2
  | inr h2 => exact absurd h2 hc

private lemma qB (x : RatQ) : ratEq x x := rfl

private lemma qF {x y : RatQ} (h : ratEq x y) : ratEq y x := h.symm

private lemma qA {x y z : RatQ} (hxy : ratEq x y) (hyz : ratEq y z) : ratEq x z := by
  apply qS (zN y)
  have h1 : x.num * (z.den : Int) * (y.den : Int) = (x.num * (y.den : Int)) * (z.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (z.den : Int) (y.den : Int), ← Int.mul_assoc]
  have h2 : z.num * (x.den : Int) * (y.den : Int) = (z.num * (y.den : Int)) * (x.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (y.den : Int), ← Int.mul_assoc]
  rw [h1, h2, hxy, ← hyz]
  rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]

private lemma zO (x : RatQ) : ratEq x 0 ↔ x.num = 0 := by
  unfold ratEq
  change x.num * (1 : Int) = 0 * (x.den : Int) ↔ x.num = 0
  rw [Int.mul_one, Int.zero_mul]

private lemma ratEq_ofInt_iff (a b : Int) : ratEq (RatQ.ofInt a) (RatQ.ofInt b) ↔ a = b := by
  unfold ratEq RatQ.ofInt RatQ.den
  simp

private lemma qv {a : Int} {g : Nat} (hg : g ∣ a.natAbs) :
    (a / (g : Int)) * (g : Int) = a := by
  have hd : (g : Int) ∣ a := by
    rcases hg with ⟨k, hk⟩
    cases a with
    | ofNat m =>
      refine ⟨(k : Int), ?_⟩
      change (m : Int) = (g : Int) * (k : Int)
      exact_mod_cast hk
    | negSucc m =>
      refine ⟨-(k : Int), ?_⟩
      have h1 : (Int.negSucc m).natAbs = m + 1 := rfl
      rw [h1] at hk
      rw [Int.negSucc_eq, Int.mul_neg]
      exact congrArg Neg.neg (by exact_mod_cast hk)
  have h := Int.mul_ediv_cancel' hd
  rw [Int.mul_comm] at h
  exact h

private lemma mkReduced_spec (a : Int) (b : Nat) (hb : b ≠ 0) :
    (RatQ.mkReduced a b).num * (b : Int) = a * ((RatQ.mkReduced a b).den : Int) := by
  unfold RatQ.mkReduced RatQ.den
  have hb_eq : (b == 0) = false := by
    cases b with
    | zero => exact absurd rfl hb
    | succ _ => rfl
  rw [hb_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hg_pos : 0 < Nat.gcd a.natAbs b := Nat.gcd_pos_of_pos_right a.natAbs (Nat.pos_of_ne_zero hb)
  have hg_ne : Nat.gcd a.natAbs b ≠ 0 := Nat.ne_of_gt hg_pos
  have hg_eq : (Nat.gcd a.natAbs b == 0) = false := beq_false_of_ne hg_ne
  simp only [hg_eq, Bool.false_eq_true, ↓reduceIte]
  have hga : Nat.gcd a.natAbs b ∣ a.natAbs := Nat.gcd_dvd_left a.natAbs b
  have hgb : Nat.gcd a.natAbs b ∣ b := Nat.gcd_dvd_right a.natAbs b
  have hbg_pos : 0 < b / Nat.gcd a.natAbs b :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hgb) hg_pos
  have hbg_sub : b / Nat.gcd a.natAbs b - 1 + 1 = b / Nat.gcd a.natAbs b :=
    Nat.sub_add_cancel hbg_pos
  rw [hbg_sub]
  have hb_eq2 : (b : Int) = (Nat.gcd a.natAbs b : Int) * ((b / Nat.gcd a.natAbs b : Nat) : Int) := by
    have := Nat.mul_div_cancel' hgb
    exact_mod_cast this.symm
  rw [hb_eq2, ← Int.mul_assoc, qv hga]

private lemma qm (x y : RatQ) :
    (x + y).num * ((x.den * y.den : Nat) : Int) =
      (x.num * (y.den : Int) + y.num * (x.den : Int)) * ((x + y).den : Int) :=
  mkReduced_spec _ _ (Nat.mul_ne_zero (qN x) (qN y))

private lemma qd (x y : RatQ) :
    (x * y).num * ((x.den * y.den : Nat) : Int) =
      (x.num * y.num) * ((x * y).den : Int) :=
  mkReduced_spec _ _ (Nat.mul_ne_zero (qN x) (qN y))

private lemma qC {x₁ x₂ y₁ y₂ : RatQ}
    (hx : ratEq x₁ x₂) (hy : ratEq y₁ y₂) : ratEq (x₁ + y₁) (x₂ + y₂) := by
  unfold ratEq at hx hy ⊢
  have h1 := qm x₁ y₁
  have h2 := qm x₂ y₂
  apply qS (c := ((x₁.den * y₁.den : Nat) : Int) * ((x₂.den * y₂.den : Nat) : Int))
  · exact Int.mul_ne_zero
      (by exact_mod_cast Nat.mul_ne_zero (qN x₁) (qN y₁))
      (by exact_mod_cast Nat.mul_ne_zero (qN x₂) (qN y₂))
  have hl : (x₁ + y₁).num * ((x₂ + y₂).den : Int) *
      (((x₁.den * y₁.den : Nat) : Int) * ((x₂.den * y₂.den : Nat) : Int)) =
      ((x₁ + y₁).num * ((x₁.den * y₁.den : Nat) : Int)) * ((x₂ + y₂).den : Int) *
        ((x₂.den * y₂.den : Nat) : Int) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hr : (x₂ + y₂).num * ((x₁ + y₁).den : Int) *
      (((x₁.den * y₁.den : Nat) : Int) * ((x₂.den * y₂.den : Nat) : Int)) =
      ((x₂ + y₂).num * ((x₂.den * y₂.den : Nat) : Int)) * ((x₁ + y₁).den : Int) *
        ((x₁.den * y₁.den : Nat) : Int) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hl, hr, h1, h2]
  simp only [Int.natCast_mul, Int.add_mul]
  have t1 : x₁.num * (y₁.den : Int) * ((x₁ + y₁).den : Int) * ((x₂ + y₂).den : Int) *
        ((x₂.den : Int) * (y₂.den : Int)) =
      (x₁.num * (x₂.den : Int)) * (y₁.den : Int) * (y₂.den : Int) *
        ((x₁ + y₁).den : Int) * ((x₂ + y₂).den : Int) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have t2 : y₁.num * (x₁.den : Int) * ((x₁ + y₁).den : Int) * ((x₂ + y₂).den : Int) *
        ((x₂.den : Int) * (y₂.den : Int)) =
      (y₁.num * (y₂.den : Int)) * (x₁.den : Int) * (x₂.den : Int) *
        ((x₁ + y₁).den : Int) * ((x₂ + y₂).den : Int) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [t1, t2, hx, hy]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private lemma ratEq_neg_congr {x₁ x₂ : RatQ} (hx : ratEq x₁ x₂) : ratEq (-x₁) (-x₂) := by
  unfold ratEq at hx ⊢
  change (-x₁.num) * (x₂.den : Int) = (-x₂.num) * (x₁.den : Int)
  rw [Int.neg_mul, Int.neg_mul, hx]

private lemma qW {x₁ x₂ y₁ y₂ : RatQ}
    (hx : ratEq x₁ x₂) (hy : ratEq y₁ y₂) : ratEq (x₁ - y₁) (x₂ - y₂) :=
  qC hx (ratEq_neg_congr hy)

private lemma qE {x₁ x₂ y₁ y₂ : RatQ}
    (hx : ratEq x₁ x₂) (hy : ratEq y₁ y₂) : ratEq (x₁ * y₁) (x₂ * y₂) := by
  unfold ratEq at hx hy ⊢
  have h1 := qd x₁ y₁
  have h2 := qd x₂ y₂
  apply qS (c := ((x₁.den * y₁.den : Nat) : Int) * ((x₂.den * y₂.den : Nat) : Int))
  · exact Int.mul_ne_zero
      (by exact_mod_cast Nat.mul_ne_zero (qN x₁) (qN y₁))
      (by exact_mod_cast Nat.mul_ne_zero (qN x₂) (qN y₂))
  have hl : (x₁ * y₁).num * ((x₂ * y₂).den : Int) *
      (((x₁.den * y₁.den : Nat) : Int) * ((x₂.den * y₂.den : Nat) : Int)) =
      ((x₁ * y₁).num * ((x₁.den * y₁.den : Nat) : Int)) * ((x₂ * y₂).den : Int) *
        ((x₂.den * y₂.den : Nat) : Int) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hr : (x₂ * y₂).num * ((x₁ * y₁).den : Int) *
      (((x₁.den * y₁.den : Nat) : Int) * ((x₂.den * y₂.den : Nat) : Int)) =
      ((x₂ * y₂).num * ((x₂.den * y₂.den : Nat) : Int)) * ((x₁ * y₁).den : Int) *
        ((x₁.den * y₁.den : Nat) : Int) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hl, hr, h1, h2]
  simp only [Int.natCast_mul]
  have t1 : x₁.num * y₁.num * ((x₁ * y₁).den : Int) * ((x₂ * y₂).den : Int) *
        ((x₂.den : Int) * (y₂.den : Int)) =
      (x₁.num * (x₂.den : Int)) * (y₁.num * (y₂.den : Int)) *
        ((x₁ * y₁).den : Int) * ((x₂ * y₂).den : Int) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [t1, hx, hy]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private lemma qe (x y : RatQ) : ratEq (x + y) (y + x) := by
  unfold ratEq
  have h1 := qm x y
  have h2 := qm y x
  apply qS (c := ((x.den * y.den : Nat) : Int))
  · exact_mod_cast Nat.mul_ne_zero (qN x) (qN y)
  have h2' : (y + x).num * ((x.den * y.den : Nat) : Int) =
      (x.num * (y.den : Int) + y.num * (x.den : Int)) * ((y + x).den : Int) := by
    rw [Nat.mul_comm x.den y.den, Int.add_comm]
    exact h2
  calc (x + y).num * ((y + x).den : Int) * ((x.den * y.den : Nat) : Int)
      = ((x + y).num * ((x.den * y.den : Nat) : Int)) * ((y + x).den : Int) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = (x.num * (y.den : Int) + y.num * (x.den : Int)) * ((x + y).den : Int) * ((y + x).den : Int) := by
        rw [h1]
    _ = ((x.num * (y.den : Int) + y.num * (x.den : Int)) * ((y + x).den : Int)) * ((x + y).den : Int) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = (y + x).num * ((x.den * y.den : Nat) : Int) * ((x + y).den : Int) := by rw [← h2']
    _ = (y + x).num * ((x + y).den : Int) * ((x.den * y.den : Nat) : Int) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private lemma qJ (x : RatQ) : ratEq (x + 0) x := by
  unfold ratEq
  have h1 := qm x 0
  have h0d : ((0 : RatQ).den : Int) = 1 := rfl
  have h0n : (0 : RatQ).num = 0 := rfl
  have hmul : ((x.den * (0 : RatQ).den : Nat) : Int) = (x.den : Int) := by
    change ((x.den * 1 : Nat) : Int) = (x.den : Int); simp
  rw [hmul, h0d, h0n, Int.mul_one, Int.zero_mul, Int.add_zero] at h1
  exact h1

private lemma qY (x : RatQ) : ratEq (0 + x) x :=
  qA (qe 0 x) (qJ x)

private lemma qi (x : RatQ) : ratEq (x + -x) 0 := by
  rw [zO]
  have h1 := qm x (-x)
  have hneg_num : (-x).num = -x.num := rfl
  have hneg_den : (-x).den = x.den := rfl
  rw [hneg_num, hneg_den, Int.neg_mul, Int.add_right_neg, Int.zero_mul] at h1
  exact qS (c := ((x.den * x.den : Nat) : Int))
    (by exact_mod_cast Nat.mul_ne_zero (qN x) (qN x))
    (by rw [h1, Int.zero_mul])

private lemma qQ (x y z : RatQ) : ratEq ((x + y) + z) (x + (y + z)) := by
  unfold ratEq
  have hxy := qm x y
  have hyz := qm y z
  have h1 := qm (x + y) z
  have h2 := qm x (y + z)
  apply qS
    (c := (((x + y).den * z.den : Nat) : Int) * ((x.den * (y + z).den : Nat) : Int) *
      ((x.den * y.den * z.den : Nat) : Int))
  · exact Int.mul_ne_zero
      (Int.mul_ne_zero
        (by exact_mod_cast Nat.mul_ne_zero (qN (x + y)) (qN z))
        (by exact_mod_cast Nat.mul_ne_zero (qN x) (qN (y + z))))
      (by exact_mod_cast Nat.mul_ne_zero (Nat.mul_ne_zero (qN x) (qN y)) (qN z))
  have hl : (x + y + z).num * ((x + (y + z)).den : Int) *
      ((((x + y).den * z.den : Nat) : Int) * ((x.den * (y + z).den : Nat) : Int) *
        ((x.den * y.den * z.den : Nat) : Int)) =
      ((x + y + z).num * (((x + y).den * z.den : Nat) : Int)) *
        ((x + (y + z)).den : Int) * ((x.den * (y + z).den : Nat) : Int) *
        ((x.den * y.den * z.den : Nat) : Int) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hr : (x + (y + z)).num * ((x + y + z).den : Int) *
      ((((x + y).den * z.den : Nat) : Int) * ((x.den * (y + z).den : Nat) : Int) *
        ((x.den * y.den * z.den : Nat) : Int)) =
      ((x + (y + z)).num * ((x.den * (y + z).den : Nat) : Int)) *
        ((x + y + z).den : Int) * (((x + y).den * z.den : Nat) : Int) *
        ((x.den * y.den * z.den : Nat) : Int) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hl, hr, h1, h2]
  simp only [Int.natCast_mul, Int.add_mul]
  have s1 : (x + y).num * (z.den : Int) * ((x + y + z).den : Int) * ((x + (y + z)).den : Int) *
      ((x.den : Int) * ((y + z).den : Int)) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) =
      ((x + y).num * ((x.den * y.den : Nat) : Int)) *
        ((z.den : Int) * (z.den : Int) * (x.den : Int) * ((y + z).den : Int) *
          ((x + y + z).den : Int) * ((x + (y + z)).den : Int)) := by
    simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have s2 : (y + z).num * (x.den : Int) * ((x + (y + z)).den : Int) * ((x + y + z).den : Int) *
      (((x + y).den : Int) * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) =
      ((y + z).num * ((y.den * z.den : Nat) : Int)) *
        ((x.den : Int) * (x.den : Int) * (z.den : Int) * ((x + y).den : Int) *
          ((x + y + z).den : Int) * ((x + (y + z)).den : Int)) := by
    simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [s1, s2, hxy, hyz]
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm, Int.add_assoc]

private lemma qU (x y : RatQ) : ratEq (x * y) (y * x) := by
  unfold ratEq
  have h1 := qd x y
  have h2 := qd y x
  apply qS (c := ((x.den * y.den : Nat) : Int))
  · exact_mod_cast Nat.mul_ne_zero (qN x) (qN y)
  have h2' : (y * x).num * ((x.den * y.den : Nat) : Int) =
      (x.num * y.num) * ((y * x).den : Int) := by
    rw [Nat.mul_comm x.den y.den, Int.mul_comm x.num y.num]
    exact h2
  calc (x * y).num * ((y * x).den : Int) * ((x.den * y.den : Nat) : Int)
      = ((x * y).num * ((x.den * y.den : Nat) : Int)) * ((y * x).den : Int) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = (x.num * y.num) * ((x * y).den : Int) * ((y * x).den : Int) := by rw [h1]
    _ = ((x.num * y.num) * ((y * x).den : Int)) * ((x * y).den : Int) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = (y * x).num * ((x.den * y.den : Nat) : Int) * ((x * y).den : Int) := by rw [← h2']
    _ = (y * x).num * ((x * y).den : Int) * ((x.den * y.den : Nat) : Int) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private lemma qc (x : RatQ) : ratEq (x * 1) x := by
  unfold ratEq
  have h1 := qd x 1
  have hmul : ((x.den * (1 : RatQ).den : Nat) : Int) = (x.den : Int) := by
    change ((x.den * 1 : Nat) : Int) = (x.den : Int); simp
  have h1n : (1 : RatQ).num = 1 := rfl
  rw [hmul, h1n, Int.mul_one] at h1
  exact h1

private lemma qw (x : RatQ) : ratEq (1 * x) x :=
  qA (qU 1 x) (qc x)

private lemma qI (x : RatQ) : ratEq (x * 0) 0 := by
  rw [zO]
  have h1 := qd x 0
  have h0n : (0 : RatQ).num = 0 := rfl
  rw [h0n, Int.mul_zero, Int.zero_mul] at h1
  exact qS (c := ((x.den * (0 : RatQ).den : Nat) : Int))
    (by exact_mod_cast Nat.mul_ne_zero (qN x) (qN 0))
    (by rw [h1, Int.zero_mul])

private lemma qL (x : RatQ) : ratEq (0 * x) 0 :=
  qA (qU 0 x) (qI x)

private lemma qM (x y z : RatQ) : ratEq ((x * y) * z) (x * (y * z)) := by
  unfold ratEq
  have hxy := qd x y
  have hyz := qd y z
  have h1 := qd (x * y) z
  have h2 := qd x (y * z)
  apply qS
    (c := (((x * y).den * z.den : Nat) : Int) * ((x.den * (y * z).den : Nat) : Int) *
      ((x.den * y.den * z.den : Nat) : Int))
  · exact Int.mul_ne_zero
      (Int.mul_ne_zero
        (by exact_mod_cast Nat.mul_ne_zero (qN (x * y)) (qN z))
        (by exact_mod_cast Nat.mul_ne_zero (qN x) (qN (y * z))))
      (by exact_mod_cast Nat.mul_ne_zero (Nat.mul_ne_zero (qN x) (qN y)) (qN z))
  have hl : (x * y * z).num * ((x * (y * z)).den : Int) *
      ((((x * y).den * z.den : Nat) : Int) * ((x.den * (y * z).den : Nat) : Int) *
        ((x.den * y.den * z.den : Nat) : Int)) =
      ((x * y * z).num * (((x * y).den * z.den : Nat) : Int)) *
        ((x * (y * z)).den : Int) * ((x.den * (y * z).den : Nat) : Int) *
        ((x.den * y.den * z.den : Nat) : Int) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hr : (x * (y * z)).num * ((x * y * z).den : Int) *
      ((((x * y).den * z.den : Nat) : Int) * ((x.den * (y * z).den : Nat) : Int) *
        ((x.den * y.den * z.den : Nat) : Int)) =
      ((x * (y * z)).num * ((x.den * (y * z).den : Nat) : Int)) *
        ((x * y * z).den : Int) * (((x * y).den * z.den : Nat) : Int) *
        ((x.den * y.den * z.den : Nat) : Int) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hl, hr, h1, h2]
  simp only [Int.natCast_mul]
  have s1 : (x * y).num * z.num * ((x * y * z).den : Int) * ((x * (y * z)).den : Int) *
      ((x.den : Int) * ((y * z).den : Int)) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) =
      ((x * y).num * ((x.den * y.den : Nat) : Int)) *
        (z.num * (x.den : Int) * (z.den : Int) * ((y * z).den : Int) *
          ((x * y * z).den : Int) * ((x * (y * z)).den : Int)) := by
    simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have s2 : x.num * (y * z).num * ((x * (y * z)).den : Int) * ((x * y * z).den : Int) *
      (((x * y).den : Int) * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) =
      ((y * z).num * ((y.den * z.den : Nat) : Int)) *
        (x.num * (x.den : Int) * (z.den : Int) * ((x * y).den : Int) *
          ((x * y * z).den : Int) * ((x * (y * z)).den : Int)) := by
    simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [s1, s2, hxy, hyz]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private lemma qy (x y z : RatQ) : ratEq (x * (y + z)) (x * y + x * z) := by
  unfold ratEq
  have hyz := qm y z
  have hxy := qd x y
  have hxz := qd x z
  have hL := qd x (y + z)
  have hR := qm (x * y) (x * z)
  apply qS
    (c := ((x.den * (y + z).den : Nat) : Int) * (((x * y).den * (x * z).den : Nat) : Int) *
      ((x.den * y.den * z.den : Nat) : Int))
  · exact Int.mul_ne_zero
      (Int.mul_ne_zero
        (by exact_mod_cast Nat.mul_ne_zero (qN x) (qN (y + z)))
        (by exact_mod_cast Nat.mul_ne_zero (qN (x * y)) (qN (x * z))))
      (by exact_mod_cast Nat.mul_ne_zero (Nat.mul_ne_zero (qN x) (qN y)) (qN z))
  have hl : (x * (y + z)).num * ((x * y + x * z).den : Int) *
      (((x.den * (y + z).den : Nat) : Int) * (((x * y).den * (x * z).den : Nat) : Int) *
        ((x.den * y.den * z.den : Nat) : Int)) =
      ((x * (y + z)).num * ((x.den * (y + z).den : Nat) : Int)) *
        ((x * y + x * z).den : Int) * (((x * y).den * (x * z).den : Nat) : Int) *
        ((x.den * y.den * z.den : Nat) : Int) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hr : (x * y + x * z).num * ((x * (y + z)).den : Int) *
      (((x.den * (y + z).den : Nat) : Int) * (((x * y).den * (x * z).den : Nat) : Int) *
        ((x.den * y.den * z.den : Nat) : Int)) =
      ((x * y + x * z).num * (((x * y).den * (x * z).den : Nat) : Int)) *
        ((x * (y + z)).den : Int) * ((x.den * (y + z).den : Nat) : Int) *
        ((x.den * y.den * z.den : Nat) : Int) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hl, hr, hL, hR]
  simp only [Int.natCast_mul, Int.add_mul]
  have sL : x.num * (y + z).num * ((x * (y + z)).den : Int) * ((x * y + x * z).den : Int) *
      (((x * y).den : Int) * ((x * z).den : Int)) * ((x.den : Int) * (y.den : Int) * (z.den : Int)) =
      ((y + z).num * ((y.den * z.den : Nat) : Int)) *
        (x.num * (x.den : Int) * ((x * y).den : Int) * ((x * z).den : Int) *
          ((x * (y + z)).den : Int) * ((x * y + x * z).den : Int)) := by
    simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have sR1 : (x * y).num * ((x * z).den : Int) * ((x * y + x * z).den : Int) *
      ((x * (y + z)).den : Int) * ((x.den : Int) * ((y + z).den : Int)) *
      ((x.den : Int) * (y.den : Int) * (z.den : Int)) =
      ((x * y).num * ((x.den * y.den : Nat) : Int)) *
        ((x.den : Int) * (z.den : Int) * ((x * z).den : Int) * ((y + z).den : Int) *
          ((x * (y + z)).den : Int) * ((x * y + x * z).den : Int)) := by
    simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have sR2 : (x * z).num * ((x * y).den : Int) * ((x * y + x * z).den : Int) *
      ((x * (y + z)).den : Int) * ((x.den : Int) * ((y + z).den : Int)) *
      ((x.den : Int) * (y.den : Int) * (z.den : Int)) =
      ((x * z).num * ((x.den * z.den : Nat) : Int)) *
        ((x.den : Int) * (y.den : Int) * ((x * y).den : Int) * ((y + z).den : Int) *
          ((x * (y + z)).den : Int) * ((x * y + x * z).den : Int)) := by
    simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [sL, sR1, sR2, hyz, hxy, hxz]
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private lemma qz (x y z : RatQ) : ratEq ((x + y) * z) (x * z + y * z) :=
  qA (qU (x + y) z)
    (qA (qy z x y)
      (qC (qU z x) (qU z y)))

private lemma ratEq_mul_neg (x y : RatQ) : ratEq (x * (-y)) (-(x * y)) := by
  have h1 : ratEq (x * y + x * (-y)) 0 :=
    qA (qF (qy x y (-y)))
      (qA (qE (qB x) (qi y)) (qI x))
  have h2 : ratEq (-(x * y) + (x * y + x * (-y))) (-(x * y)) :=
    qA (qC (qB _) h1) (qJ _)
  have h3 : ratEq (-(x * y) + (x * y + x * (-y))) (x * (-y)) :=
    qA (qF (qQ (-(x * y)) (x * y) (x * (-y))))
      (qA (qC (qA (qe _ _) (qi _)) (qB _))
        (qY _))
  exact qA (qF h3) h2

private lemma zg (x y : RatQ) : ratEq ((-x) * y) (-(x * y)) :=
  qA (qU (-x) y)
    (qA (ratEq_mul_neg y x) (ratEq_neg_congr (qU y x)))

private lemma ratEq_mul_inv {x : RatQ} (hx : ¬ ratEq x 0) : ratEq (x * ratInv x) 1 := by
  have hnum : x.num ≠ 0 := fun h => hx ((zO x).mpr h)
  have hnat : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum
  unfold ratEq
  have hm := qd x (ratInv x)
  apply qS (c := ((x.den * (ratInv x).den : Nat) : Int))
  · exact_mod_cast Nat.mul_ne_zero (qN x) (qN (ratInv x))
  have h1d : ((1 : RatQ).den : Int) = 1 := rfl
  have h1n : (1 : RatQ).num = 1 := rfl
  rw [h1d, h1n, Int.mul_one, Int.one_mul, hm]
  have hinv_spec : (ratInv x).num * (x.num : Int) = (x.den : Int) * ((ratInv x).den : Int) := by
    unfold ratInv
    have hbeq : (x.num == 0) = false := beq_false_of_ne hnum
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hpos : x.num > 0
    · simp only [hpos, ↓reduceIte]
      have hspec := mkReduced_spec (x.den : Int) x.num.natAbs hnat
      have hxn : (x.num.natAbs : Int) = x.num := Int.natAbs_of_nonneg (by omega)
      rw [hxn] at hspec
      exact hspec
    · simp only [hpos, ↓reduceIte]
      have hspec := mkReduced_spec (-(x.den : Int)) x.num.natAbs hnat
      have hxn : (x.num.natAbs : Int) = -x.num := by omega
      rw [hxn, Int.mul_neg, Int.neg_mul] at hspec
      exact Int.neg_inj.mp hspec
  simp only [Int.natCast_mul]
  calc x.num * (ratInv x).num * ((x * ratInv x).den : Int)
      = ((ratInv x).num * x.num) * ((x * ratInv x).den : Int) := by rw [Int.mul_comm x.num]
    _ = (x.den : Int) * ((ratInv x).den : Int) * ((x * ratInv x).den : Int) := by rw [hinv_spec]
    _ = ((x * ratInv x).den : Int) * ((x.den : Int) * ((ratInv x).den : Int)) := by
        simp only [Int.mul_assoc, Int.mul_comm]

private lemma ratEq_ofInt_add (a b : Int) :
    ratEq (RatQ.ofInt a + RatQ.ofInt b) (RatQ.ofInt (a + b)) := by
  unfold ratEq
  have h := qm (RatQ.ofInt a) (RatQ.ofInt b)
  change (RatQ.ofInt a + RatQ.ofInt b).num * (1 : Int) =
    (a + b) * ((RatQ.ofInt a + RatQ.ofInt b).den : Int)
  have hd : (((RatQ.ofInt a).den * (RatQ.ofInt b).den : Nat) : Int) = 1 := rfl
  have ha : (RatQ.ofInt a).num = a := rfl
  have hb : (RatQ.ofInt b).num = b := rfl
  have had : ((RatQ.ofInt a).den : Int) = 1 := rfl
  have hbd : ((RatQ.ofInt b).den : Int) = 1 := rfl
  rw [hd, ha, hb, had, hbd, Int.mul_one, Int.mul_one, Int.mul_one] at h
  rw [Int.mul_one]
  exact h

private lemma qZ (a b : Int) :
    ratEq (RatQ.ofInt a * RatQ.ofInt b) (RatQ.ofInt (a * b)) := by
  unfold ratEq
  have h := qd (RatQ.ofInt a) (RatQ.ofInt b)
  change (RatQ.ofInt a * RatQ.ofInt b).num * (1 : Int) =
    (a * b) * ((RatQ.ofInt a * RatQ.ofInt b).den : Int)
  have hd : (((RatQ.ofInt a).den * (RatQ.ofInt b).den : Nat) : Int) = 1 := rfl
  have ha : (RatQ.ofInt a).num = a := rfl
  have hb : (RatQ.ofInt b).num = b := rfl
  rw [hd, ha, hb] at h
  exact h

private lemma qD {n : Nat} {f g : Nat → RatQ}
    (h : ∀ i, i < n → ratEq (f i) (g i)) : ratEq (sumRatQ n f) (sumRatQ n g) := by
  induction n with
  | zero => exact qB 0
  | succ k ih =>
    exact qC (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

private lemma qa (n : Nat) : ratEq (sumRatQ n (fun _ => 0)) 0 := by
  induction n with
  | zero => exact qB 0
  | succ k ih => exact qA (qC ih (qB 0)) (qJ 0)

private lemma qg (n : Nat) (f g : Nat → RatQ) :
    ratEq (sumRatQ n (fun i => f i + g i)) (sumRatQ n f + sumRatQ n g) := by
  induction n with
  | zero => exact qF (qJ 0)
  | succ k ih =>
    simp only [sumRatQ]
    refine qA (qC ih (qB _)) ?_
    refine qA (qQ _ _ _) ?_
    refine qA (qC (qB _) (qF (qQ _ _ _))) ?_
    refine qA (qC (qB _) (qC (qe _ _) (qB _))) ?_
    refine qA (qC (qB _) (qQ _ _ _)) ?_
    exact qF (qQ _ _ _)

private lemma qn (n : Nat) (c : RatQ) (f : Nat → RatQ) :
    ratEq (c * sumRatQ n f) (sumRatQ n (fun i => c * f i)) := by
  induction n with
  | zero => exact qI c
  | succ k ih =>
    simp only [sumRatQ]
    exact qA (qy c _ _) (qC ih (qB _))

private lemma zY (n : Nat) (f : Nat → RatQ) (c : RatQ) :
    ratEq (sumRatQ n f * c) (sumRatQ n (fun i => f i * c)) := by
  induction n with
  | zero => exact qL c
  | succ k ih =>
    simp only [sumRatQ]
    exact qA (qz _ _ c) (qC ih (qB _))

private lemma zA (m n : Nat) (f : Nat → Nat → RatQ) :
    ratEq (sumRatQ m (fun i => sumRatQ n (fun j => f i j)))
          (sumRatQ n (fun j => sumRatQ m (fun i => f i j))) := by
  induction m with
  | zero => exact qF (qa n)
  | succ k ih =>
    simp only [sumRatQ]
    exact qA (qC ih (qB _)) (qF (qg n _ _))

private lemma qX {n k : Nat} (hk : k < n) (f : Nat → RatQ)
    (h0 : ∀ i, i < n → i ≠ k → ratEq (f i) 0) :
    ratEq (sumRatQ n f) (f k) := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    simp only [sumRatQ]
    by_cases hkm : k = m
    · subst hkm
      have hz : ratEq (sumRatQ k f) 0 :=
        qA (qD (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)))
          (qa k)
      exact qA (qC hz (qB _)) (qY _)
    · have hk' : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm
      have hfm : ratEq (f m) 0 := h0 m (Nat.lt_succ_self m) (Ne.symm hkm)
      exact qA (qC (ih hk' (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne)) hfm)
        (qJ _)

/-! #### Prime Arithmetic, `ℤ_{(p)}`, Valuation, and `𝔽_p` Reduction -/

private lemma zh {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hg : Nat.gcd p a = 1 := by
      cases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with
      | inl h1 => exact h1
      | inr hp2 =>
        have hpa : p ∣ a := hp2 ▸ Nat.gcd_dvd_right p a
        exact absurd hpa ha
    have h1 : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd (Nat.dvd_mul_right p b) h
    rw [Nat.gcd_mul_right, hg, Nat.one_mul] at h1
    exact h1

private lemma prime_dvd_pow {p a k : Nat} (hp : IsPrimeNat p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    rw [Nat.pow_zero] at h
    have : p ≤ 1 := Nat.le_of_dvd Nat.one_pos h
    have := hp.1
    omega
  | succ m ih =>
    rw [Nat.pow_succ] at h
    cases zh hp h with
    | inl h1 => exact ih h1
    | inr h2 => exact h2

private lemma binom_gt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k' =>
      change binom m (k' + 1) + binom m k' = 0
      rw [ih (by omega), ih (by omega)]

private lemma binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change binom m (m + 1) + binom m m = 1
    rw [binom_gt (Nat.lt_succ_self m), ih]

private lemma binom_zero (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

private lemma binom_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change binom m 1 + binom m 0 = m + 1
    rw [ih, binom_zero]

private lemma binom_mul_eq (n k : Nat) : (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => simp [binom]
  | succ m ih =>
    cases k with
    | zero =>
      rw [binom_one (m + 2), binom_zero (m + 1)]
      omega
    | succ k' =>
      have hrec : binom (m + 2) (k' + 2) = binom (m + 1) (k' + 2) + binom (m + 1) (k' + 1) := rfl
      rw [hrec, Nat.mul_add]
      have hA := ih (k' + 1)
      have hB := ih k'
      have hC : (k' + 2) * binom (m + 1) (k' + 1) = (k' + 1) * binom (m + 1) (k' + 1) + binom (m + 1) (k' + 1) := by
        have : k' + 2 = (k' + 1) + 1 := rfl
        rw [this, Nat.add_mul, Nat.one_mul]
      rw [hA, hC, hB]
      have hrec2 : binom (m + 1) (k' + 1) = binom m (k' + 1) + binom m k' := rfl
      rw [hrec2]
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega

private lemma prime_dvd_binom {p k : Nat} (hp : IsPrimeNat p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ binom p k := by
  cases p with
  | zero => have := hp.1; omega
  | succ p' =>
    cases k with
    | zero => omega
    | succ k' =>
      have heq := binom_mul_eq p' k'
      have hdvd : (p' + 1) ∣ (k' + 1) * binom (p' + 1) (k' + 1) := ⟨binom p' k', heq⟩
      cases zh hp hdvd with
      | inl h1 =>
        have hle := Nat.le_of_dvd hk0 h1
        omega
      | inr h2 => exact h2

private def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

private lemma sumNat_dvd {p n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → p ∣ f i) :
    p ∣ sumNat n f := by
  induction n with
  | zero => exact Nat.dvd_zero p
  | succ k ih =>
    exact Nat.dvd_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

private lemma add_one_pow_binom (a n : Nat) :
    (a + 1) ^ n = sumNat (n + 1) (fun k => binom n k * a ^ k) := by
  induction n with
  | zero => simp [sumNat, binom]
  | succ m ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one]
    have hmul : sumNat (m + 1) (fun k => binom m k * a ^ k) * a =
        sumNat (m + 1) (fun k => binom m k * a ^ (k + 1)) := by
      clear ih
      induction m + 1 with
      | zero => simp [sumNat]
      | succ r ihr =>
        simp only [sumNat, Nat.add_mul, ihr, Nat.mul_assoc, Nat.pow_succ]
    rw [hmul]
    have hshift : ∀ r : Nat,
        sumNat r (fun k => binom m k * a ^ (k + 1)) + sumNat (r + 1) (fun k => binom m k * a ^ k) =
        sumNat (r + 1) (fun k => binom (m + 1) k * a ^ k) := by
      intro r
      induction r with
      | zero => simp [sumNat, binom]
      | succ j ihj =>
        have h1 : sumNat (j + 1) (fun k => binom m k * a ^ (k + 1)) =
            sumNat j (fun k => binom m k * a ^ (k + 1)) + binom m j * a ^ (j + 1) := rfl
        have h2 : sumNat (j + 2) (fun k => binom m k * a ^ k) =
            sumNat (j + 1) (fun k => binom m k * a ^ k) + binom m (j + 1) * a ^ (j + 1) := rfl
        have h3 : sumNat (j + 2) (fun k => binom (m + 1) k * a ^ k) =
            sumNat (j + 1) (fun k => binom (m + 1) k * a ^ k) + binom (m + 1) (j + 1) * a ^ (j + 1) := rfl
        have hrec : binom (m + 1) (j + 1) = binom m (j + 1) + binom m j := rfl
        rw [h1, h2, h3, hrec, Nat.add_mul]
        omega
    have htop := hshift m
    have htopL : sumNat (m + 1) (fun k => binom m k * a ^ (k + 1)) =
        sumNat m (fun k => binom m k * a ^ (k + 1)) + binom m m * a ^ (m + 1) := rfl
    have htopR : sumNat (m + 2) (fun k => binom (m + 1) k * a ^ k) =
        sumNat (m + 1) (fun k => binom (m + 1) k * a ^ k) + binom (m + 1) (m + 1) * a ^ (m + 1) := rfl
    rw [htopL, htopR, binom_self m, binom_self (m + 1)]
    omega

private lemma fermat_pow_mod {p : Nat} (hp : IsPrimeNat p) (a : Nat) :
    a ^ p % p = a % p := by
  induction a with
  | zero =>
    have hp0 : p ≠ 0 := by have := hp.1; omega
    rw [Nat.zero_pow (Nat.pos_of_ne_zero hp0)]
  | succ k ih =>
    rw [add_one_pow_binom k p]
    cases p with
    | zero => have := hp.1; omega
    | succ p' =>
      have hstep : ∀ r : Nat,
          sumNat (r + 1) (fun j => binom (p' + 1) j * k ^ j) =
          binom (p' + 1) 0 * k ^ 0 + sumNat r (fun j => binom (p' + 1) (j + 1) * k ^ (j + 1)) := by
        intro r
        induction r with
        | zero => simp [sumNat]
        | succ s ihs =>
          have h1 : sumNat (s + 2) (fun j => binom (p' + 1) j * k ^ j) =
              sumNat (s + 1) (fun j => binom (p' + 1) j * k ^ j) + binom (p' + 1) (s + 1) * k ^ (s + 1) := rfl
          have h2 : sumNat (s + 1) (fun j => binom (p' + 1) (j + 1) * k ^ (j + 1)) =
              sumNat s (fun j => binom (p' + 1) (j + 1) * k ^ (j + 1)) + binom (p' + 1) (s + 1) * k ^ (s + 1) := rfl
          rw [h1, h2, ihs]
          omega
      have hsplit : sumNat (p' + 2) (fun j => binom (p' + 1) j * k ^ j) =
          binom (p' + 1) 0 * k ^ 0 +
          sumNat p' (fun j => binom (p' + 1) (j + 1) * k ^ (j + 1)) +
          binom (p' + 1) (p' + 1) * k ^ (p' + 1) := by
        change sumNat (p' + 1) (fun j => binom (p' + 1) j * k ^ j) +
          binom (p' + 1) (p' + 1) * k ^ (p' + 1) = _
        rw [hstep p']
      rw [hsplit]
      have hmid : (p' + 1) ∣ sumNat p' (fun j => binom (p' + 1) (j + 1) * k ^ (j + 1)) := by
        apply sumNat_dvd
        intro j hj
        exact Nat.dvd_mul_right_of_dvd (prime_dvd_binom hp (Nat.succ_pos j) (Nat.succ_lt_succ hj)) _
      have hb0 : binom (p' + 1) 0 = 1 := rfl
      rw [hb0, binom_self (p' + 1), Nat.pow_zero, Nat.one_mul, Nat.one_mul]
      rcases hmid with ⟨m, hm⟩
      rw [hm]
      have hmod : (1 + (p' + 1) * m + k ^ (p' + 1)) % (p' + 1) = (1 + k ^ (p' + 1)) % (p' + 1) := by
        have : 1 + (p' + 1) * m + k ^ (p' + 1) = 1 + k ^ (p' + 1) + (p' + 1) * m := by omega
        rw [this, Nat.add_mul_mod_self_left]
      rw [hmod, Nat.add_mod, ih, ← Nat.add_mod, Nat.add_comm]

private lemma powMod_eq (p a e : Nat) : powMod p a e = a ^ e % p := by
  induction e with
  | zero => simp [powMod]
  | succ k ih =>
    simp only [powMod, ih, Nat.pow_succ, Nat.mul_comm (a ^ k) a, Nat.mul_mod, Nat.mod_mod]

private lemma fermat_inv_mod {p b : Nat} (hp : IsPrimeNat p) (hb : ¬ p ∣ b) :
    (b * powMod p (b % p) (p - 2)) % p = 1 % p := by
  rw [powMod_eq]
  have h1 : (b * ((b % p) ^ (p - 2) % p)) % p = (b ^ (p - 1)) % p := by
    have hp2 : 1 + (p - 2) = p - 1 := by have := hp.1; omega
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    have hpow : b * b ^ (p - 2) = b ^ (p - 1) := by
      have : b ^ 1 * b ^ (p - 2) = b ^ (1 + (p - 2)) := (Nat.pow_add b 1 (p - 2)).symm
      rw [Nat.pow_one, hp2] at this
      exact this
    rw [hpow]
  rw [h1]
  have hferm := fermat_pow_mod hp b
  have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
  have hpow2 : b ^ p = b * b ^ (p - 1) := by
    have : b ^ ((p - 1) + 1) = b ^ (p - 1) * b := Nat.pow_succ b (p - 1)
    rw [← hp1, Nat.mul_comm] at this
    exact this
  rw [hpow2] at hferm
  have hpos : 0 < b ^ (p - 1) := by
    apply Nat.pow_pos
    cases b with
    | zero => exact absurd (Nat.dvd_zero p) hb
    | succ _ => exact Nat.succ_pos _
  have hdvd : p ∣ b * (b ^ (p - 1) - 1) := by
    have hsub : b * (b ^ (p - 1) - 1) + b = b * b ^ (p - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right b hpos)
    have hmod_eq : (b * (b ^ (p - 1) - 1) + b) % p = b % p := by rw [hsub, hferm]
    apply Nat.dvd_of_mod_eq_zero
    have h2 : (b * (b ^ (p - 1) - 1) % p + b % p) % p = b % p := by
      rw [← Nat.add_mod, hmod_eq]
    have hp0 : 0 < p := by have := hp.1; omega
    have hlt1 : b * (b ^ (p - 1) - 1) % p < p := Nat.mod_lt _ hp0
    have hlt2 : b % p < p := Nat.mod_lt _ hp0
    by_cases hsum : b * (b ^ (p - 1) - 1) % p + b % p < p
    · rw [Nat.mod_eq_of_lt hsum] at h2; omega
    · rw [Nat.mod_eq_sub_mod (by omega : p ≤ b * (b ^ (p - 1) - 1) % p + b % p),
          Nat.mod_eq_of_lt (by omega)] at h2
      omega
  cases zh hp hdvd with
  | inl hba => exact absurd hba hb
  | inr hbb =>
    rcases hbb with ⟨q, hq⟩
    have h3 : b ^ (p - 1) = 1 + p * q := by omega
    rw [h3, Nat.add_mul_mod_self_left]

private lemma qf {p : Nat} (hp : IsPrimeNat p) (x : RatQ) :
    IsLocInt p x ↔ ∃ (a : Int) (b : Nat), b ≠ 0 ∧ ¬ p ∣ b ∧ x.num * (b : Int) = a * (x.den : Int) := by
  constructor
  · intro hx
    let g := Nat.gcd x.num.natAbs x.den
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x.num.natAbs (den_pos x)
    have hgd : g ∣ x.den := Nat.gcd_dvd_right x.num.natAbs x.den
    have hgn : g ∣ x.num.natAbs := Nat.gcd_dvd_left x.num.natAbs x.den
    refine ⟨x.num / (g : Int), x.den / g, ?_, hx, ?_⟩
    · exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (den_pos x) hgd) hg_pos)
    · have hd : (x.den : Int) = (g : Int) * ((x.den / g : Nat) : Int) := by
        exact_mod_cast (Nat.mul_div_cancel' hgd).symm
      rw [hd, ← Int.mul_assoc, qv hgn]
  · rintro ⟨a, b, hb, hpb, heq⟩
    intro hpdiv
    let g := Nat.gcd x.num.natAbs x.den
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x.num.natAbs (den_pos x)
    have hgd : g ∣ x.den := Nat.gcd_dvd_right x.num.natAbs x.den
    have hgn : g ∣ x.num.natAbs := Nat.gcd_dvd_left x.num.natAbs x.den
    have hcop : Nat.gcd (x.num.natAbs / g) (x.den / g) = 1 := by
      have h1 : g * Nat.gcd (x.num.natAbs / g) (x.den / g) = g := by
        rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hgn, Nat.mul_div_cancel' hgd]
      have h2 : g * Nat.gcd (x.num.natAbs / g) (x.den / g) = g * 1 := by rw [Nat.mul_one]; exact h1
      exact Nat.eq_of_mul_eq_mul_left hg_pos h2
    have hnat : (x.num.natAbs / g) * b = a.natAbs * (x.den / g) := by
      have habs : (x.num * (b : Int)).natAbs = (a * (x.den : Int)).natAbs := congrArg Int.natAbs heq
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at habs
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * ((x.num.natAbs / g) * b) = (g * (x.num.natAbs / g)) * b := by rw [Nat.mul_assoc]
        _ = x.num.natAbs * b := by rw [Nat.mul_div_cancel' hgn]
        _ = a.natAbs * x.den := habs
        _ = a.natAbs * (g * (x.den / g)) := by rw [Nat.mul_div_cancel' hgd]
        _ = g * (a.natAbs * (x.den / g)) := by rw [← Nat.mul_assoc, Nat.mul_comm a.natAbs g, Nat.mul_assoc]
    have hdvd : p ∣ (x.num.natAbs / g) * b := by
      rw [hnat]
      exact Nat.dvd_mul_left_of_dvd hpdiv a.natAbs
    cases zh hp hdvd with
    | inl h1 =>
      have hp1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd h1 hpdiv
      have := Nat.le_of_dvd Nat.one_pos hp1
      have := hp.1
      omega
    | inr h2 => exact hpb h2

private lemma za {p : Nat} (hp : IsPrimeNat p) {x y : RatQ}
    (hxy : ratEq x y) (hx : IsLocInt p x) : IsLocInt p y := by
  rw [qf hp] at hx ⊢
  rcases hx with ⟨a, b, hb, hpb, heq⟩
  refine ⟨a, b, hb, hpb, ?_⟩
  apply qS (zN x)
  calc y.num * (b : Int) * (x.den : Int) = (y.num * (x.den : Int)) * (b : Int) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = (x.num * (y.den : Int)) * (b : Int) := by rw [← hxy]
    _ = (x.num * (b : Int)) * (y.den : Int) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = (a * (x.den : Int)) * (y.den : Int) := by rw [heq]
    _ = a * (y.den : Int) * (x.den : Int) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private lemma zF {p : Nat} (hp : IsPrimeNat p) (a : Int) :
    IsLocInt p (RatQ.ofInt a) := by
  rw [qf hp]
  refine ⟨a, 1, by omega, ?_, rfl⟩
  intro h; have := Nat.le_of_dvd Nat.one_pos h; have := hp.1; omega

private lemma zU {p : Nat} (hp : IsPrimeNat p) : IsLocInt p 0 := zF hp 0

private lemma isLocInt_one {p : Nat} (hp : IsPrimeNat p) : IsLocInt p 1 := zF hp 1

private lemma isLocInt_neg {p : Nat} (hp : IsPrimeNat p) {x : RatQ} (hx : IsLocInt p x) :
    IsLocInt p (-x) := by
  rw [qf hp] at hx ⊢
  rcases hx with ⟨a, b, hb, hpb, heq⟩
  refine ⟨-a, b, hb, hpb, ?_⟩
  change (-x.num) * (b : Int) = (-a) * (x.den : Int)
  rw [Int.neg_mul, Int.neg_mul, heq]

private lemma isLocInt_add {p : Nat} (hp : IsPrimeNat p) {x y : RatQ}
    (hx : IsLocInt p x) (hy : IsLocInt p y) : IsLocInt p (x + y) := by
  rw [qf hp] at hx hy ⊢
  rcases hx with ⟨a₁, b₁, hb₁, hpb₁, heq₁⟩
  rcases hy with ⟨a₂, b₂, hb₂, hpb₂, heq₂⟩
  refine ⟨a₁ * (b₂ : Int) + a₂ * (b₁ : Int), b₁ * b₂, Nat.mul_ne_zero hb₁ hb₂, ?_, ?_⟩
  · intro h; cases zh hp h with
    | inl h1 => exact hpb₁ h1
    | inr h2 => exact hpb₂ h2
  · have hsp := qm x y
    apply qS (c := ((x.den * y.den : Nat) : Int))
    · exact_mod_cast Nat.mul_ne_zero (qN x) (qN y)
    calc (x + y).num * ((b₁ * b₂ : Nat) : Int) * ((x.den * y.den : Nat) : Int)
        = ((x + y).num * ((x.den * y.den : Nat) : Int)) * ((b₁ * b₂ : Nat) : Int) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (x.num * (y.den : Int) + y.num * (x.den : Int)) * ((x + y).den : Int) *
            ((b₁ * b₂ : Nat) : Int) := by rw [hsp]
      _ = ((x.num * (b₁ : Int)) * (y.den : Int) * (b₂ : Int) +
           (y.num * (b₂ : Int)) * (x.den : Int) * (b₁ : Int)) * ((x + y).den : Int) := by
          simp only [Int.natCast_mul, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = ((a₁ * (x.den : Int)) * (y.den : Int) * (b₂ : Int) +
           (a₂ * (y.den : Int)) * (x.den : Int) * (b₁ : Int)) * ((x + y).den : Int) := by
          rw [heq₁, heq₂]
      _ = (a₁ * (b₂ : Int) + a₂ * (b₁ : Int)) * ((x + y).den : Int) * ((x.den * y.den : Nat) : Int) := by
          simp only [Int.natCast_mul, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private lemma isLocInt_sub {p : Nat} (hp : IsPrimeNat p) {x y : RatQ}
    (hx : IsLocInt p x) (hy : IsLocInt p y) : IsLocInt p (x - y) :=
  isLocInt_add hp hx (isLocInt_neg hp hy)

private lemma isLocInt_mul {p : Nat} (hp : IsPrimeNat p) {x y : RatQ}
    (hx : IsLocInt p x) (hy : IsLocInt p y) : IsLocInt p (x * y) := by
  rw [qf hp] at hx hy ⊢
  rcases hx with ⟨a₁, b₁, hb₁, hpb₁, heq₁⟩
  rcases hy with ⟨a₂, b₂, hb₂, hpb₂, heq₂⟩
  refine ⟨a₁ * a₂, b₁ * b₂, Nat.mul_ne_zero hb₁ hb₂, ?_, ?_⟩
  · intro h; cases zh hp h with
    | inl h1 => exact hpb₁ h1
    | inr h2 => exact hpb₂ h2
  · have hsp := qd x y
    apply qS (c := ((x.den * y.den : Nat) : Int))
    · exact_mod_cast Nat.mul_ne_zero (qN x) (qN y)
    calc (x * y).num * ((b₁ * b₂ : Nat) : Int) * ((x.den * y.den : Nat) : Int)
        = ((x * y).num * ((x.den * y.den : Nat) : Int)) * ((b₁ * b₂ : Nat) : Int) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (x.num * y.num) * ((x * y).den : Int) * ((b₁ * b₂ : Nat) : Int) := by rw [hsp]
      _ = (x.num * (b₁ : Int)) * (y.num * (b₂ : Int)) * ((x * y).den : Int) := by
          simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (a₁ * (x.den : Int)) * (a₂ * (y.den : Int)) * ((x * y).den : Int) := by rw [heq₁, heq₂]
      _ = a₁ * a₂ * ((x * y).den : Int) * ((x.den * y.den : Nat) : Int) := by
          simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

private lemma isLocInt_sumRatQ {p n : Nat} (hp : IsPrimeNat p) {f : Nat → RatQ}
    (h : ∀ i, i < n → IsLocInt p (f i)) : IsLocInt p (sumRatQ n f) := by
  induction n with
  | zero => exact zU hp
  | succ k ih =>
    exact isLocInt_add hp (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

private def natValP (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if h : 2 ≤ p ∧ p ∣ (n + 1) then
      have : (n + 1) / p < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (Nat.lt_of_lt_of_le (by omega) h.1)
      1 + natValP p ((n + 1) / p)
    else 0

private lemma natValP_dvd {p : Nat} (hp : 2 ≤ p) : ∀ n : Nat, n ≠ 0 →
    p ^ natValP p n ∣ n ∧ ¬ (p ∣ n / p ^ natValP p n) := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih hn
  cases n with
    | zero => exact absurd rfl hn
    | succ m =>
      unfold natValP
      by_cases hd : p ∣ (m + 1)
      · have hcond : 2 ≤ p ∧ p ∣ (m + 1) := ⟨hp, hd⟩
        rw [dif_pos hcond]
        have hlt : (m + 1) / p < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
        have hpos : (m + 1) / p ≠ 0 :=
          Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hd) (by omega))
        rcases ih ((m + 1) / p) hlt hpos with ⟨h1, h2⟩
        constructor
        · rw [Nat.add_comm 1, Nat.pow_succ]
          rcases h1 with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hmul := Nat.mul_div_cancel' hd
          rw [hq] at hmul
          calc m + 1 = p * (p ^ natValP p ((m + 1) / p) * q) := hmul.symm
            _ = p ^ natValP p ((m + 1) / p) * p * q := by
              rw [← Nat.mul_assoc, Nat.mul_comm p (p ^ natValP p ((m + 1) / p))]
        · rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm _ p, ← Nat.div_div_eq_div_mul]
          exact h2
      · have hcond : ¬ (2 ≤ p ∧ p ∣ (m + 1)) := fun h => hd h.2
        rw [dif_neg hcond, Nat.pow_zero, Nat.div_one]
        exact ⟨Nat.one_dvd _, hd⟩

private def valP (p : Nat) (x : RatQ) : Nat :=
  natValP p (x.num.natAbs / Nat.gcd x.num.natAbs x.den)

private lemma valP_factorization {p : Nat} (hp : IsPrimeNat p) {x : RatQ}
    (hx : IsLocInt p x) (hnz : ¬ ratEq x 0) :
    ∃ u : RatQ, IsLocInt p u ∧ IsLocInt p (ratInv u) ∧
      ratEq (u * ratInv u) 1 ∧
      ratEq x (RatQ.ofInt ((p ^ valP p x : Nat) : Int) * u) := by
  let g := Nat.gcd x.num.natAbs x.den
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x.num.natAbs (den_pos x)
  have hgn : g ∣ x.num.natAbs := Nat.gcd_dvd_left x.num.natAbs x.den
  have hgd : g ∣ x.den := Nat.gcd_dvd_right x.num.natAbs x.den
  have hnum_ne : x.num ≠ 0 := fun h => hnz ((zO x).mpr h)
  have hnum_pos : 0 < x.num.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hnum_ne)
  have hred_ne : x.num.natAbs / g ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hnum_pos hgn) hg_pos)
  let e := valP p x
  have hvp := natValP_dvd hp.1 (x.num.natAbs / g) hred_ne
  have hpe_dvd : p ^ e ∣ x.num.natAbs / g := hvp.1
  have hpe_ndvd : ¬ p ∣ (x.num.natAbs / g) / p ^ e := hvp.2
  have hpe_pos : 0 < p ^ e := Nat.pow_pos (by have := hp.1; omega)
  have hpe_ne : ((p ^ e : Nat) : Int) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hpe_pos
  let u : RatQ := x * ratInv (RatQ.ofInt ((p ^ e : Nat) : Int))
  have hpe_nz : ¬ ratEq (RatQ.ofInt ((p ^ e : Nat) : Int)) 0 := by
    rw [zO]; exact hpe_ne
  have hfac : ratEq x (RatQ.ofInt ((p ^ e : Nat) : Int) * u) := by
    have h1 := ratEq_mul_inv hpe_nz
    have h2 : ratEq (RatQ.ofInt ((p ^ e : Nat) : Int) * u)
        (x * (RatQ.ofInt ((p ^ e : Nat) : Int) * ratInv (RatQ.ofInt ((p ^ e : Nat) : Int)))) :=
      qA (qF (qM _ _ _))
        (qA (qE (qU _ _) (qB _)) (qM _ _ _))
    exact qF (qA h2 (qA (qE (qB x) h1) (qc x)))
  -- Compute reduced representation of `u`: `num_red / p^e` over `den / g`
  let aRed := x.num / (g : Int)
  let bRed := x.den / g
  have hbRed_ne : bRed ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (den_pos x) hgd) hg_pos)
  have haRed_abs : aRed.natAbs = x.num.natAbs / g := by
    have h1 := qv hgn
    have h2 : aRed.natAbs * g = x.num.natAbs := by
      have habs := congrArg Int.natAbs h1
      rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
      exact habs
    apply Nat.eq_of_mul_eq_mul_right hg_pos
    rw [h2, Nat.div_mul_cancel hgn]
  have hpe_dvd_aRed : p ^ e ∣ aRed.natAbs := haRed_abs ▸ hpe_dvd
  let aUnit := aRed / ((p ^ e : Nat) : Int)
  have haUnit_eq : aUnit * ((p ^ e : Nat) : Int) = aRed :=
    qv hpe_dvd_aRed
  have haUnit_abs : aUnit.natAbs = (x.num.natAbs / g) / p ^ e := by
    have habs := congrArg Int.natAbs haUnit_eq
    rw [Int.natAbs_mul, Int.natAbs_natCast, haRed_abs] at habs
    apply Nat.eq_of_mul_eq_mul_right hpe_pos
    rw [habs, Nat.div_mul_cancel hpe_dvd]
  have haUnit_ne : aUnit ≠ 0 := by
    intro h0
    have : aUnit.natAbs = 0 := by rw [h0]; rfl
    rw [haUnit_abs] at this
    have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hred_ne) hpe_dvd) hpe_pos
    omega
  have hu_eq : u.num * (bRed : Int) = aUnit * (u.den : Int) := by
    have hx_red : x.num * (bRed : Int) = aRed * (x.den : Int) := by
      have hd : (x.den : Int) = (g : Int) * (bRed : Int) := by
        exact_mod_cast (Nat.mul_div_cancel' hgd).symm
      rw [hd, ← Int.mul_assoc, qv hgn]
    have hfac_eq : x.num * ((RatQ.ofInt ((p ^ e : Nat) : Int) * u).den : Int) =
        (RatQ.ofInt ((p ^ e : Nat) : Int) * u).num * (x.den : Int) := hfac
    have hmul_sp := qd (RatQ.ofInt ((p ^ e : Nat) : Int)) u
    have h1d : (((RatQ.ofInt ((p ^ e : Nat) : Int)).den * u.den : Nat) : Int) = (u.den : Int) := by
      change ((1 * u.den : Nat) : Int) = (u.den : Int); simp
    rw [h1d] at hmul_sp
    have hmul_num : (RatQ.ofInt ((p ^ e : Nat) : Int)).num = ((p ^ e : Nat) : Int) := rfl
    rw [hmul_num] at hmul_sp
    apply qS (c := ((p ^ e : Nat) : Int) * (x.den : Int) * ((RatQ.ofInt ((p ^ e : Nat) : Int) * u).den : Int))
    · exact Int.mul_ne_zero (Int.mul_ne_zero hpe_ne (zN x)) (zN _)
    calc u.num * (bRed : Int) * (((p ^ e : Nat) : Int) * (x.den : Int) * ((RatQ.ofInt ((p ^ e : Nat) : Int) * u).den : Int))
        = ((((p ^ e : Nat) : Int) * u.num) * ((RatQ.ofInt ((p ^ e : Nat) : Int) * u).den : Int)) *
            (x.den : Int) * (bRed : Int) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = ((RatQ.ofInt ((p ^ e : Nat) : Int) * u).num * (u.den : Int)) * (x.den : Int) * (bRed : Int) := by
          rw [← hmul_sp]
      _ = ((RatQ.ofInt ((p ^ e : Nat) : Int) * u).num * (x.den : Int)) * (u.den : Int) * (bRed : Int) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (x.num * ((RatQ.ofInt ((p ^ e : Nat) : Int) * u).den : Int)) * (u.den : Int) * (bRed : Int) := by
          rw [← hfac_eq]
      _ = (x.num * (bRed : Int)) * (u.den : Int) * ((RatQ.ofInt ((p ^ e : Nat) : Int) * u).den : Int) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (aRed * (x.den : Int)) * (u.den : Int) * ((RatQ.ofInt ((p ^ e : Nat) : Int) * u).den : Int) := by
          rw [hx_red]
      _ = ((aUnit * ((p ^ e : Nat) : Int)) * (x.den : Int)) * (u.den : Int) *
            ((RatQ.ofInt ((p ^ e : Nat) : Int) * u).den : Int) := by rw [haUnit_eq]
      _ = aUnit * (u.den : Int) * (((p ^ e : Nat) : Int) * (x.den : Int) *
            ((RatQ.ofInt ((p ^ e : Nat) : Int) * u).den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hu_loc : IsLocInt p u := by
    rw [qf hp]
    exact ⟨aUnit, bRed, hbRed_ne, hx, hu_eq⟩
  have hu_nz : ¬ ratEq u 0 := by
    intro h0
    have hnum0 : u.num = 0 := (zO u).mp h0
    rw [hnum0, Int.zero_mul] at hu_eq
    cases Int.mul_eq_zero.mp hu_eq.symm with
    | inl h => exact haUnit_ne h
    | inr h => exact zN u h
  have huinv_mul : ratEq (u * ratInv u) 1 := ratEq_mul_inv hu_nz
  have huinv_loc : IsLocInt p (ratInv u) := by
    rw [qf hp]
    have hsign : (if aUnit > 0 then (bRed : Int) else -(bRed : Int)) * (aUnit : Int) =
        (if aUnit > 0 then (bRed : Int) else -(bRed : Int)) * (aUnit : Int) := rfl
    refine ⟨if aUnit > 0 then (bRed : Int) else -(bRed : Int), aUnit.natAbs,
      Int.natAbs_ne_zero.mpr haUnit_ne, haUnit_abs ▸ hpe_ndvd, ?_⟩
    have hmul_sp := qd u (ratInv u)
    have h1e : (u * ratInv u).num * (1 : Int) = 1 * ((u * ratInv u).den : Int) := huinv_mul
    rw [Int.mul_one, Int.one_mul] at h1e
    rw [h1e] at hmul_sp
    have huinv_spec : u.num * (ratInv u).num = (u.den : Int) * ((ratInv u).den : Int) := by
      apply qS (zN (u * ratInv u))
      rw [← hmul_sp]
      simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm]
    apply qS (c := aUnit * (u.den : Int))
    · exact Int.mul_ne_zero haUnit_ne (zN u)
    have hcase : aUnit * (if aUnit > 0 then (bRed : Int) else -(bRed : Int)) =
        (bRed : Int) * (aUnit.natAbs : Int) := by
      by_cases hpos : aUnit > 0
      · simp only [hpos, ↓reduceIte]
        have h1 : (aUnit.natAbs : Int) = aUnit := Int.natAbs_of_nonneg (by omega)
        rw [h1, Int.mul_comm]
      · simp only [hpos, ↓reduceIte]
        have h1 : (aUnit.natAbs : Int) = -aUnit := by omega
        rw [h1, Int.mul_neg, Int.mul_neg, Int.mul_comm]
    let s : Int := if aUnit > 0 then (bRed : Int) else -(bRed : Int)
    have hcase' : aUnit * s = (bRed : Int) * (aUnit.natAbs : Int) := hcase
    change (ratInv u).num * (aUnit.natAbs : Int) * (aUnit * (u.den : Int)) =
      s * ((ratInv u).den : Int) * (aUnit * (u.den : Int))
    calc (ratInv u).num * (aUnit.natAbs : Int) * (aUnit * (u.den : Int))
        = (ratInv u).num * (aUnit * (u.den : Int)) * (aUnit.natAbs : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (aUnit.natAbs : Int), ← Int.mul_assoc]
      _ = (ratInv u).num * (u.num * (bRed : Int)) * (aUnit.natAbs : Int) := by rw [← hu_eq]
      _ = (u.num * (ratInv u).num) * ((bRed : Int) * (aUnit.natAbs : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = ((u.den : Int) * ((ratInv u).den : Int)) * (aUnit * s) := by rw [huinv_spec, hcase']
      _ = s * ((ratInv u).den : Int) * (aUnit * (u.den : Int)) := by
          rw [Int.mul_comm aUnit s, Int.mul_comm ((u.den : Int) * ((ratInv u).den : Int)),
            Int.mul_assoc s, Int.mul_comm aUnit ((u.den : Int) * ((ratInv u).den : Int)),
            Int.mul_assoc (u.den : Int), Int.mul_comm (u.den : Int),
            Int.mul_assoc ((ratInv u).den : Int), Int.mul_comm aUnit (u.den : Int),
            ← Int.mul_assoc s ((ratInv u).den : Int)]
  exact ⟨u, hu_loc, huinv_loc, huinv_mul, hfac⟩

private lemma int_emod_mul_mod {p : Nat} (hp : 2 ≤ p) (a : Int) (b : Nat) :
    ((a * (b : Int)).emod (p : Int)).toNat = ((a.emod (p : Int)).toNat * (b % p)) % p := by
  have h1 : (a * (b : Int)) % (p : Int) = ((a % (p : Int)) * ((b : Int) % (p : Int))) % (p : Int) :=
    Int.mul_emod a (b : Int) (p : Int)
  have ha_nn : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  have hb_eq : (b : Int) % (p : Int) = ((b % p : Nat) : Int) := rfl
  change ((a * (b : Int)) % (p : Int)).toNat = ((a % (p : Int)).toNat * (b % p)) % p
  rw [h1, hb_eq]
  have ha_eq : a % (p : Int) = ((a % (p : Int)).toNat : Int) := (Int.toNat_of_nonneg ha_nn).symm
  rw [ha_eq]
  rfl

private lemma int_emod_add_mod {p : Nat} (hp : 2 ≤ p) (a b : Int) :
    ((a + b).emod (p : Int)).toNat = ((a.emod (p : Int)).toNat + (b.emod (p : Int)).toNat) % p := by
  have h1 : (a + b) % (p : Int) = (a % (p : Int) + b % (p : Int)) % (p : Int) :=
    Int.add_emod a b (p : Int)
  have ha_nn : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  have hb_nn : 0 ≤ b % (p : Int) := Int.emod_nonneg b (by omega)
  change ((a + b) % (p : Int)).toNat = ((a % (p : Int)).toNat + (b % (p : Int)).toNat) % p
  rw [h1]
  have ha_eq : a % (p : Int) = ((a % (p : Int)).toNat : Int) := (Int.toNat_of_nonneg ha_nn).symm
  have hb_eq : b % (p : Int) = ((b % (p : Int)).toNat : Int) := (Int.toNat_of_nonneg hb_nn).symm
  rw [ha_eq, hb_eq]
  rfl

private lemma zB {p : Nat} (hp : IsPrimeNat p) {x : RatQ}
    {a : Int} {b : Nat} (hpb : ¬ p ∣ b) (heq : x.num * (b : Int) = a * (x.den : Int)) :
    redMod p x = ((a.emod (p : Int)).toNat * powMod p (b % p) (p - 2)) % p := by
  unfold redMod
  dsimp only
  let g := Nat.gcd x.num.natAbs x.den
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x.num.natAbs (den_pos x)
  have hg_eq : (Nat.gcd x.num.natAbs x.den == 0) = false := beq_false_of_ne (Nat.ne_of_gt hg_pos)
  simp only [hg_eq, Bool.false_eq_true, ↓reduceIte]
  let a' := x.num / (g : Int)
  let b' := x.den / g
  have hgn : g ∣ x.num.natAbs := Nat.gcd_dvd_left x.num.natAbs x.den
  have hgd : g ∣ x.den := Nat.gcd_dvd_right x.num.natAbs x.den
  have hxloc : IsLocInt p x := by
    rw [qf hp]
    refine ⟨a, b, ?_, hpb, heq⟩
    intro h0; exact hpb (h0 ▸ Nat.dvd_zero p)
  have hpb' : ¬ p ∣ b' := hxloc
  have hcross : a' * (b : Int) = a * (b' : Int) := by
    apply qS (c := (g : Int))
    · exact_mod_cast Nat.ne_of_gt hg_pos
    have hd : (b' : Int) * (g : Int) = (x.den : Int) := by
      exact_mod_cast Nat.div_mul_cancel hgd
    calc a' * (b : Int) * (g : Int) = (a' * (g : Int)) * (b : Int) := by
          simp only [Int.mul_left_comm, Int.mul_comm]
      _ = x.num * (b : Int) := by rw [qv hgn]
      _ = a * (x.den : Int) := heq
      _ = a * ((b' : Int) * (g : Int)) := by rw [hd]
      _ = a * (b' : Int) * (g : Int) := by rw [Int.mul_assoc]
  have hmod_cross : ((a'.emod (p : Int)).toNat * (b % p)) % p =
      ((a.emod (p : Int)).toNat * (b' % p)) % p := by
    rw [← int_emod_mul_mod hp.1 a' b, ← int_emod_mul_mod hp.1 a b', hcross]
  have hinv_b := fermat_inv_mod hp hpb
  have hinv_b' := fermat_inv_mod hp hpb'
  let ib := powMod p (b % p) (p - 2)
  let ib' := powMod p (b' % p) (p - 2)
  have hmul1 : ∀ u : Nat, (u * (1 % p)) % p = u % p := fun u => by
    rw [Nat.mul_mod_mod, Nat.mul_one]
  calc ((a'.emod (p : Int)).toNat * ib') % p
      = (((a'.emod (p : Int)).toNat * ib') * (1 % p)) % p := (hmul1 _).symm
    _ = (((a'.emod (p : Int)).toNat * ib') * ((b * ib) % p)) % p := by rw [hinv_b]
    _ = (((a'.emod (p : Int)).toNat * b) * (ib' * ib)) % p := by
        rw [Nat.mul_mod_mod]; congr 1; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = (((a'.emod (p : Int)).toNat * (b % p)) % p * (ib' * ib)) % p := by
        rw [Nat.mod_mul_mod, Nat.mul_mod ((a'.emod (p : Int)).toNat * (b % p)),
          Nat.mul_mod (a'.emod (p : Int)).toNat (b % p), Nat.mod_mod,
          ← Nat.mul_mod (a'.emod (p : Int)).toNat b, ← Nat.mul_mod]
    _ = (((a.emod (p : Int)).toNat * (b' % p)) % p * (ib' * ib)) % p := by rw [hmod_cross]
    _ = (((a.emod (p : Int)).toNat * b') * (ib' * ib)) % p := by
        rw [Nat.mod_mul_mod, Nat.mul_mod ((a.emod (p : Int)).toNat * (b' % p)),
          Nat.mul_mod (a.emod (p : Int)).toNat (b' % p), Nat.mod_mod,
          ← Nat.mul_mod (a.emod (p : Int)).toNat b', ← Nat.mul_mod]
    _ = (((a.emod (p : Int)).toNat * ib) * (b' * ib')) % p := by
        congr 1; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = (((a.emod (p : Int)).toNat * ib) * ((b' * ib') % p)) % p := (Nat.mul_mod_mod _ _ _).symm
    _ = (((a.emod (p : Int)).toNat * ib) * (1 % p)) % p := by rw [hinv_b']
    _ = ((a.emod (p : Int)).toNat * ib) % p := hmul1 _

private lemma redMod_congr {p : Nat} (hp : IsPrimeNat p) {x y : RatQ}
    (hxy : ratEq x y) (hx : IsLocInt p x) : redMod p x = redMod p y := by
  have hx' := (qf hp x).mp hx
  rcases hx' with ⟨a, b, hb, hpb, heq⟩
  have heq_y : y.num * (b : Int) = a * (y.den : Int) := by
    apply qS (zN x)
    calc y.num * (b : Int) * (x.den : Int) = (y.num * (x.den : Int)) * (b : Int) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (x.num * (y.den : Int)) * (b : Int) := by rw [← hxy]
      _ = (x.num * (b : Int)) * (y.den : Int) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (a * (x.den : Int)) * (y.den : Int) := by rw [heq]
      _ = a * (y.den : Int) * (x.den : Int) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [zB hp hpb heq, zB hp hpb heq_y]

private lemma zd {p : Nat} (hp : IsPrimeNat p) (a : Int) :
    redMod p (RatQ.ofInt a) = (a.emod (p : Int)).toNat := by
  have h1 : ¬ p ∣ 1 := fun h => by have := Nat.le_of_dvd Nat.one_pos h; have := hp.1; omega
  rw [zB hp (a := a) (b := 1) h1 rfl]
  have hinv := fermat_inv_mod hp h1
  rw [Nat.one_mul] at hinv
  rw [Nat.mul_mod, hinv, ← Nat.mul_mod, Nat.mul_one]
  have hlt : (a.emod (p : Int)).toNat < p := by
    change (a % (p : Int)).toNat < p
    have := Int.emod_lt_of_pos a (by have := hp.1; omega : (0 : Int) < (p : Int))
    have := Int.emod_nonneg a (by have := hp.1; omega : (p : Int) ≠ 0)
    omega
  exact Nat.mod_eq_of_lt hlt

private lemma redMod_lt {p : Nat} (hp : IsPrimeNat p) (x : RatQ) : redMod p x < p :=
  Nat.mod_lt _ (by have := hp.1; omega)

private lemma redMod_add {p : Nat} (hp : IsPrimeNat p) {x y : RatQ}
    (hx : IsLocInt p x) (hy : IsLocInt p y) :
    redMod p (x + y) = (redMod p x + redMod p y) % p := by
  rcases (qf hp x).mp hx with ⟨a₁, b₁, hb₁, hpb₁, heq₁⟩
  rcases (qf hp y).mp hy with ⟨a₂, b₂, hb₂, hpb₂, heq₂⟩
  have hpb12 : ¬ p ∣ b₁ * b₂ := fun h => by
    cases zh hp h with
    | inl h1 => exact hpb₁ h1
    | inr h2 => exact hpb₂ h2
  have heq12 : (x + y).num * ((b₁ * b₂ : Nat) : Int) =
      (a₁ * (b₂ : Int) + a₂ * (b₁ : Int)) * ((x + y).den : Int) := by
    have hsp := qm x y
    apply qS (c := ((x.den * y.den : Nat) : Int))
    · exact_mod_cast Nat.mul_ne_zero (qN x) (qN y)
    calc (x + y).num * ((b₁ * b₂ : Nat) : Int) * ((x.den * y.den : Nat) : Int)
        = ((x + y).num * ((x.den * y.den : Nat) : Int)) * ((b₁ * b₂ : Nat) : Int) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (x.num * (y.den : Int) + y.num * (x.den : Int)) * ((x + y).den : Int) *
            ((b₁ * b₂ : Nat) : Int) := by rw [hsp]
      _ = ((x.num * (b₁ : Int)) * (y.den : Int) * (b₂ : Int) +
           (y.num * (b₂ : Int)) * (x.den : Int) * (b₁ : Int)) * ((x + y).den : Int) := by
          simp only [Int.natCast_mul, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = ((a₁ * (x.den : Int)) * (y.den : Int) * (b₂ : Int) +
           (a₂ * (y.den : Int)) * (x.den : Int) * (b₁ : Int)) * ((x + y).den : Int) := by
          rw [heq₁, heq₂]
      _ = (a₁ * (b₂ : Int) + a₂ * (b₁ : Int)) * ((x + y).den : Int) * ((x.den * y.den : Nat) : Int) := by
          simp only [Int.natCast_mul, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [zB hp hpb12 heq12, zB hp hpb₁ heq₁,
    zB hp hpb₂ heq₂]
  rw [int_emod_add_mod hp.1, int_emod_mul_mod hp.1, int_emod_mul_mod hp.1]
  let i1 := powMod p (b₁ % p) (p - 2)
  let i2 := powMod p (b₂ % p) (p - 2)
  let i12 := powMod p (b₁ * b₂ % p) (p - 2)
  have hi12 : i12 % p = (i1 * i2) % p := by
    simp only [i12, i1, i2, powMod_eq]
    rw [Nat.mod_mod, ← Nat.pow_mod (b₁ * b₂) (p - 2) p, Nat.mul_pow, Nat.mul_mod,
      Nat.pow_mod b₁, Nat.pow_mod b₂]
  rw [Nat.mul_mod, hi12, ← Nat.mul_mod, Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod]
  have ht1 : (((a₁.emod (p : Int)).toNat * (b₂ % p)) % p * (i1 * i2)) % p =
      ((a₁.emod (p : Int)).toNat * i1) % p := by
    have hinv2 := fermat_inv_mod hp hpb₂
    calc (((a₁.emod (p : Int)).toNat * (b₂ % p)) % p * (i1 * i2)) % p
        = (((a₁.emod (p : Int)).toNat * b₂) * (i1 * i2)) % p := by
          rw [Nat.mod_mul_mod, Nat.mul_mod ((a₁.emod (p : Int)).toNat * (b₂ % p)),
            Nat.mul_mod (a₁.emod (p : Int)).toNat (b₂ % p), Nat.mod_mod,
            ← Nat.mul_mod (a₁.emod (p : Int)).toNat b₂, ← Nat.mul_mod]
      _ = (((a₁.emod (p : Int)).toNat * i1) * (b₂ * i2)) % p := by
          congr 1; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = (((a₁.emod (p : Int)).toNat * i1) * ((b₂ * i2) % p)) % p := by rw [Nat.mul_mod_mod]
      _ = (((a₁.emod (p : Int)).toNat * i1) * (1 % p)) % p := by rw [hinv2]
      _ = ((a₁.emod (p : Int)).toNat * i1) % p := by rw [Nat.mul_mod_mod, Nat.mul_one]
  have ht2 : (((a₂.emod (p : Int)).toNat * (b₁ % p)) % p * (i1 * i2)) % p =
      ((a₂.emod (p : Int)).toNat * i2) % p := by
    have hinv1 := fermat_inv_mod hp hpb₁
    calc (((a₂.emod (p : Int)).toNat * (b₁ % p)) % p * (i1 * i2)) % p
        = (((a₂.emod (p : Int)).toNat * b₁) * (i1 * i2)) % p := by
          rw [Nat.mod_mul_mod, Nat.mul_mod ((a₂.emod (p : Int)).toNat * (b₁ % p)),
            Nat.mul_mod (a₂.emod (p : Int)).toNat (b₁ % p), Nat.mod_mod,
            ← Nat.mul_mod (a₂.emod (p : Int)).toNat b₁, ← Nat.mul_mod]
      _ = (((a₂.emod (p : Int)).toNat * i2) * (b₁ * i1)) % p := by
          congr 1; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = (((a₂.emod (p : Int)).toNat * i2) * ((b₁ * i1) % p)) % p := by rw [Nat.mul_mod_mod]
      _ = (((a₂.emod (p : Int)).toNat * i2) * (1 % p)) % p := by rw [hinv1]
      _ = ((a₂.emod (p : Int)).toNat * i2) % p := by rw [Nat.mul_mod_mod, Nat.mul_one]
  rw [ht1, ht2]

private lemma redMod_mul {p : Nat} (hp : IsPrimeNat p) {x y : RatQ}
    (hx : IsLocInt p x) (hy : IsLocInt p y) :
    redMod p (x * y) = (redMod p x * redMod p y) % p := by
  rcases (qf hp x).mp hx with ⟨a₁, b₁, hb₁, hpb₁, heq₁⟩
  rcases (qf hp y).mp hy with ⟨a₂, b₂, hb₂, hpb₂, heq₂⟩
  have hpb12 : ¬ p ∣ b₁ * b₂ := fun h => by
    cases zh hp h with
    | inl h1 => exact hpb₁ h1
    | inr h2 => exact hpb₂ h2
  have heq12 : (x * y).num * ((b₁ * b₂ : Nat) : Int) = (a₁ * a₂) * ((x * y).den : Int) := by
    have hsp := qd x y
    apply qS (c := ((x.den * y.den : Nat) : Int))
    · exact_mod_cast Nat.mul_ne_zero (qN x) (qN y)
    calc (x * y).num * ((b₁ * b₂ : Nat) : Int) * ((x.den * y.den : Nat) : Int)
        = ((x * y).num * ((x.den * y.den : Nat) : Int)) * ((b₁ * b₂ : Nat) : Int) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (x.num * y.num) * ((x * y).den : Int) * ((b₁ * b₂ : Nat) : Int) := by rw [hsp]
      _ = (x.num * (b₁ : Int)) * (y.num * (b₂ : Int)) * ((x * y).den : Int) := by
          simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (a₁ * (x.den : Int)) * (a₂ * (y.den : Int)) * ((x * y).den : Int) := by rw [heq₁, heq₂]
      _ = a₁ * a₂ * ((x * y).den : Int) * ((x.den * y.den : Nat) : Int) := by
          simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [zB hp hpb12 heq12, zB hp hpb₁ heq₁,
    zB hp hpb₂ heq₂]
  have hmul_em : ((a₁ * a₂).emod (p : Int)).toNat =
      ((a₁.emod (p : Int)).toNat * (a₂.emod (p : Int)).toNat) % p := by
    have h1 : (a₁ * a₂) % (p : Int) = (a₁ % (p : Int) * (a₂ % (p : Int))) % (p : Int) :=
      Int.mul_emod a₁ a₂ (p : Int)
    have ha1 := Int.emod_nonneg a₁ (by have := hp.1; omega : (p : Int) ≠ 0)
    have ha2 := Int.emod_nonneg a₂ (by have := hp.1; omega : (p : Int) ≠ 0)
    change ((a₁ * a₂) % (p : Int)).toNat = ((a₁ % (p : Int)).toNat * (a₂ % (p : Int)).toNat) % p
    rw [h1]
    have e1 : a₁ % (p : Int) = ((a₁ % (p : Int)).toNat : Int) := (Int.toNat_of_nonneg ha1).symm
    have e2 : a₂ % (p : Int) = ((a₂ % (p : Int)).toNat : Int) := (Int.toNat_of_nonneg ha2).symm
    rw [e1, e2]; rfl
  rw [hmul_em]
  let i1 := powMod p (b₁ % p) (p - 2)
  let i2 := powMod p (b₂ % p) (p - 2)
  let i12 := powMod p (b₁ * b₂ % p) (p - 2)
  have hi12 : i12 % p = (i1 * i2) % p := by
    simp only [i12, i1, i2, powMod_eq]
    rw [Nat.mod_mod, ← Nat.pow_mod (b₁ * b₂) (p - 2) p, Nat.mul_pow, Nat.mul_mod,
      Nat.pow_mod b₁, Nat.pow_mod b₂]
  rw [Nat.mul_mod, hi12, ← Nat.mul_mod, Nat.mod_mul_mod]
  rw [Nat.mul_mod ((a₁.emod (p : Int)).toNat * i1 % p), Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
  congr 1
  change (a₁.emod (p : Int)).toNat * (a₂.emod (p : Int)).toNat * (i1 * i2) =
    (a₁.emod (p : Int)).toNat * i1 * ((a₂.emod (p : Int)).toNat * i2)
  simp only [Nat.mul_assoc, Nat.mul_left_comm]

private lemma redMod_sumRatQ {p n : Nat} (hp : IsPrimeNat p) {f : Nat → RatQ}
    (h : ∀ i, i < n → IsLocInt p (f i)) :
    redMod p (sumRatQ n f) = sumMod p n (fun i => redMod p (f i)) := by
  induction n with
  | zero => exact zd hp 0
  | succ k ih =>
    simp only [sumRatQ, sumMod]
    rw [redMod_add hp (isLocInt_sumRatQ hp (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k)),
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

private lemma redMod_pow {p e : Nat} (hp : IsPrimeNat p) :
    redMod p (RatQ.ofInt ((p ^ e : Nat) : Int)) = if e = 0 then 1 % p else 0 := by
  rw [zd hp]
  cases e with
  | zero =>
    have hlt : 1 < p := by have := hp.1; omega
    simp only [Nat.pow_zero, ↓reduceIte]
    have : ((1 : Int).emod (p : Int)).toNat = 1 % p := by exact_mod_cast rfl
    exact this
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.pow_succ]
    change ((((p ^ k * p : Nat) : Int)) % (p : Int)).toNat = 0
    have hdvd : (p : Int) ∣ (((p ^ k * p : Nat) : Int)) := by
      refine ⟨(p ^ k : Nat), ?_⟩
      rw [Int.natCast_mul, Int.mul_comm]
    rw [Int.emod_eq_zero_of_dvd hdvd]
    rfl

end ConcreteArith

section MatrixAlgebraAndRank

private lemma ratEq_sub_add {x y : RatQ} : ratEq ((x - y) + y) x :=
  qA (qQ x (-y) y)
    (qA (qC (qB x) (qA (qe (-y) y) (qi y)))
      (qJ x))

private lemma ratEq_add_sub_cancel {x y : RatQ} : ratEq ((x + y) - y) x :=
  qA (qQ x y (-y))
    (qA (qC (qB x) (qi y))
      (qJ x))

private lemma ratEq_neg_neg (x : RatQ) : ratEq (-(-x)) x := by
  change (-(-x.num)) * (x.den : Int) = x.num * (x.den : Int)
  rw [Int.neg_neg]

private lemma zV (x : RatQ) : ratEq (x - x) 0 := qi x

private lemma zk (x : RatQ) : ratEq (0 - x) (-x) := qY (-x)

private lemma zL (x : RatQ) : ratEq (x - 0) x :=
  qA (qC (qB x) (by rfl : ratEq (-0) 0)) (qJ x)

private lemma ratEq_sub_eq_zero_iff {x y : RatQ} : ratEq (x - y) 0 ↔ ratEq x y := by
  constructor
  · intro h
    have h1 := qC h (qB y)
    exact qA (qF ratEq_sub_add) (qA h1 (qY y))
  · intro h
    exact qA (qW h (qB y)) (zV y)

private lemma sumRatQ_sub (n : Nat) (f g : Nat → RatQ) :
    ratEq (sumRatQ n (fun i => f i - g i)) (sumRatQ n f - sumRatQ n g) := by
  induction n with
  | zero => exact qF (zV 0)
  | succ k ih =>
    simp only [sumRatQ]
    have h1 : ratEq (sumRatQ k (fun i => f i - g i) + (f k - g k))
        ((sumRatQ k f - sumRatQ k g) + (f k - g k)) :=
      qC ih (qB _)
    have h2 : ratEq ((sumRatQ k f + -sumRatQ k g) + (f k + -g k))
        ((sumRatQ k f + f k) + -(sumRatQ k g + g k)) := by
      have hneg : ratEq (-(sumRatQ k g + g k)) (-sumRatQ k g + -g k) := by
        have hsum : ratEq ((sumRatQ k g + g k) + (-sumRatQ k g + -g k)) 0 := by
          have ha : ratEq ((sumRatQ k g + g k) + (-sumRatQ k g + -g k))
              ((sumRatQ k g + -sumRatQ k g) + (g k + -g k)) := by
            refine qA (qQ _ _ _) ?_
            refine qA (qC (qB _) (qF (qQ _ _ _))) ?_
            refine qA (qC (qB _) (qC (qe _ _) (qB _))) ?_
            refine qA (qC (qB _) (qQ _ _ _)) ?_
            exact qF (qQ _ _ _)
          exact qA ha (qA (qC (qi _) (qi _)) (qJ 0))
        have hadd := qC (qB (-(sumRatQ k g + g k))) hsum
        have hl : ratEq (-(sumRatQ k g + g k) + ((sumRatQ k g + g k) + (-sumRatQ k g + -g k)))
            (-sumRatQ k g + -g k) := by
          refine qA (qF (qQ _ _ _)) ?_
          refine qA (qC (qA (qe _ _) (qi _)) (qB _)) ?_
          exact qY _
        exact qF (qA (qF hl) (qA hadd (qJ _)))
      refine qA ?_ (qC (qB _) (qF hneg))
      refine qA (qQ _ _ _) ?_
      refine qA (qC (qB _) (qF (qQ _ _ _))) ?_
      refine qA (qC (qB _) (qC (qe _ _) (qB _))) ?_
      refine qA (qC (qB _) (qQ _ _ _)) ?_
      exact qF (qQ _ _ _)
    exact qA h1 h2

private lemma qo {m n : Nat} (hmn : m ≤ n) (f : Nat → RatQ)
    (hz : ∀ i, m ≤ i → i < n → ratEq (f i) 0) :
    ratEq (sumRatQ n f) (sumRatQ m f) := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; exact qB 0
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; exact qB _
    · have hle : m ≤ k := by omega
      simp only [sumRatQ]
      have hih := ih hle (fun i hi1 hi2 => hz i hi1 (Nat.lt_succ_of_lt hi2))
      have hk0 := hz k hle (Nat.lt_succ_self k)
      exact qA (qC hih hk0) (qJ _)

private lemma exists_ne_zero_of_sumRatQ_ne_zero {n : Nat} {f : Nat → RatQ}
    (h : ¬ ratEq (sumRatQ n f) 0) : ∃ i : Nat, i < n ∧ ¬ ratEq (f i) 0 := by
  induction n with
  | zero => exact absurd (qB 0) h
  | succ k ih =>
    by_cases hk : ratEq (f k) 0
    · have hprev : ¬ ratEq (sumRatQ k f) 0 := by
        intro h0
        apply h
        exact qA (qC h0 hk) (qJ 0)
      rcases ih hprev with ⟨i, hi, hfi⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
    · exact ⟨k, Nat.lt_succ_self k, hk⟩

private def swapIdx (a b t : Nat) : Nat :=
  if t == a then b else if t == b then a else t

private lemma zD (a b t : Nat) : swapIdx a b (swapIdx a b t) = t := by
  unfold swapIdx
  by_cases h1 : t = a
  · subst h1
    by_cases h2 : t = b
    · subst h2; simp
    · have hba : (b == t) = false := beq_false_of_ne (Ne.symm h2)
      simp [hba]
  · by_cases h2 : t = b
    · subst h2
      have hab : (t == a) = false := beq_false_of_ne h1
      simp [hab]
    · have ha : (t == a) = false := beq_false_of_ne h1
      have hb : (t == b) = false := beq_false_of_ne h2
      simp [ha, hb]

private lemma swapIdx_lt {n a b t : Nat} (ha : a < n) (hb : b < n) (ht : t < n) :
    swapIdx a b t < n := by
  unfold swapIdx
  by_cases h1 : (t == a) = true
  · simp [h1, hb]
  · by_cases h2 : (t == b) = true
    · simp [h1, h2, ha]
    · simp [h1, h2, ht]

private lemma sumRatQ_replace {n k : Nat} (hk : k < n) (f : Nat → RatQ) (v : RatQ) :
    ratEq (sumRatQ n (fun i => if i == k then v else f i)) (sumRatQ n f + (v - f k)) := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumRatQ]
    by_cases hkm : k = m
    · subst hkm
      have hcongr : ratEq (sumRatQ k (fun i => if i == k then v else f i)) (sumRatQ k f) := by
        apply qD
        intro i hi
        have hne : (i == k) = false := beq_false_of_ne (by omega)
        simp [hne, qB]
      simp only [beq_self_eq_true, ↓reduceIte]
      have h1 : ratEq (sumRatQ k f + v) ((sumRatQ k f + f k) + (v - f k)) := by
        have hsub : ratEq (f k + (v - f k)) v :=
          qA (qe _ _) ratEq_sub_add
        exact qA (qC (qB _) (qF hsub))
          (qF (qQ _ _ _))
      exact qA (qC hcongr (qB v)) h1
    · have hk' : k < m := by omega
      have hne : (m == k) = false := beq_false_of_ne (Ne.symm hkm)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      refine qA (qC (ih hk') (qB (f m))) ?_
      refine qA (qQ _ _ _) ?_
      refine qA (qC (qB _) (qe _ _)) ?_
      exact qF (qQ _ _ _)

private lemma sumRatQ_swap {n a b : Nat} (ha : a < n) (hb : b < n) (f : Nat → RatQ) :
    ratEq (sumRatQ n (fun i => f (swapIdx a b i))) (sumRatQ n f) := by
  by_cases hab : a = b
  · subst hab
    apply qD
    intro i _
    unfold swapIdx
    by_cases h : (i == a) = true
    · have hieq : i = a := eq_of_beq h
      subst hieq; simp [qB]
    · simp [h, qB]
  · let g : Nat → RatQ := fun i => if i == a then f b else f i
    have hgb : g b = f b := by
      simp only [g, beq_false_of_ne (Ne.symm hab), Bool.false_eq_true, ↓reduceIte]
    have hstep1 : ratEq (sumRatQ n g) (sumRatQ n f + (f b - f a)) := sumRatQ_replace ha f (f b)
    have hstep2 : ratEq (sumRatQ n (fun i => if i == b then f a else g i))
        (sumRatQ n g + (f a - f b)) := by
      have h := sumRatQ_replace hb g (f a)
      rw [hgb] at h; exact h
    have hcongr : ratEq (sumRatQ n (fun i => f (swapIdx a b i)))
        (sumRatQ n (fun i => if i == b then f a else g i)) := by
      apply qD
      intro i _
      unfold swapIdx
      by_cases hia : i = a
      · subst hia
        have hne : (i == b) = false := beq_false_of_ne hab
        simp [g, hne, qB]
      · by_cases hib : i = b
        · subst hib
          have hne : (i == a) = false := beq_false_of_ne hia
          simp [hne, qB]
        · have hne1 : (i == a) = false := beq_false_of_ne hia
          have hne2 : (i == b) = false := beq_false_of_ne hib
          simp only [g, hne1, hne2, Bool.false_eq_true, ↓reduceIte]
          exact qB (f i)
    refine qA hcongr (qA hstep2 ?_)
    refine qA (qC hstep1 (qB _)) ?_
    refine qA (qQ _ _ _) ?_
    have hcancel : ratEq ((f b - f a) + (f a - f b)) 0 := by
      refine qA (qQ _ _ _) ?_
      refine qA (qC (qB _) (qF (qQ _ _ _))) ?_
      refine qA (qC (qB _)
        (qC (qA (qe _ _) (qi _)) (qB _))) ?_
      refine qA (qC (qB _) (qY _)) ?_
      exact qi _
    exact qA (qC (qB _) hcancel) (qJ _)

-- Matrix algebra over Q

private lemma qR (m r : Nat) (A : MatQ) : MatEqQ m r A A :=
  fun _ _ _ _ => qB _

private lemma qp {m r : Nat} {A B : MatQ} (h : MatEqQ m r A B) : MatEqQ m r B A :=
  fun i j hi hj => qF (h i j hi hj)

private lemma qG {m r : Nat} {A B C : MatQ}
    (h1 : MatEqQ m r A B) (h2 : MatEqQ m r B C) : MatEqQ m r A C :=
  fun i j hi hj => qA (h1 i j hi hj) (h2 i j hi hj)

private lemma qH {m k r : Nat} {A₁ A₂ B₁ B₂ : MatQ}
    (hA : MatEqQ m k A₁ A₂) (hB : MatEqQ k r B₁ B₂) :
    MatEqQ m r (matMulQ k A₁ B₁) (matMulQ k A₂ B₂) := by
  intro i j hi hj
  apply qD
  intro t ht
  exact qE (hA i t hi ht) (hB t j ht hj)

private lemma qO {m k r s : Nat} (A B C : MatQ) :
    MatEqQ m s (matMulQ r (matMulQ k A B) C) (matMulQ k A (matMulQ r B C)) := by
  intro i j _ _
  simp only [matMulQ]
  have h1 : ratEq (sumRatQ r (fun t => sumRatQ k (fun u => A i u * B u t) * C t j))
      (sumRatQ r (fun t => sumRatQ k (fun u => (A i u * B u t) * C t j))) :=
    qD (fun t _ => zY k _ _)
  have h2 : ratEq (sumRatQ r (fun t => sumRatQ k (fun u => (A i u * B u t) * C t j)))
      (sumRatQ k (fun u => sumRatQ r (fun t => (A i u * B u t) * C t j))) :=
    zA r k _
  have h3 : ratEq (sumRatQ k (fun u => sumRatQ r (fun t => (A i u * B u t) * C t j)))
      (sumRatQ k (fun u => sumRatQ r (fun t => A i u * (B u t * C t j)))) :=
    qD (fun u _ => qD (fun t _ => qM _ _ _))
  have h4 : ratEq (sumRatQ k (fun u => sumRatQ r (fun t => A i u * (B u t * C t j))))
      (sumRatQ k (fun u => A i u * sumRatQ r (fun t => B u t * C t j))) :=
    qD (fun u _ => qF (qn r _ _))
  exact qA h1 (qA h2 (qA h3 h4))

private lemma qj (m r : Nat) (A : MatQ) :
    MatEqQ m r (matMulQ m matIdQ A) A := by
  intro i j hi _
  simp only [matMulQ, matIdQ]
  have h1 := qX hi (fun t => (if i == t then (1 : RatQ) else 0) * A t j) (by
    intro t _ ht
    have hne : (i == t) = false := beq_false_of_ne (Ne.symm ht)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact qL _)
  simp only [beq_self_eq_true, ↓reduceIte] at h1
  exact qA h1 (qw _)

private lemma matEqQ_mul_id (m r : Nat) (A : MatQ) :
    MatEqQ m r (matMulQ r A matIdQ) A := by
  intro i j _ hj
  simp only [matMulQ, matIdQ]
  have h1 := qX hj (fun t => A i t * (if t == j then (1 : RatQ) else 0)) (by
    intro t _ ht
    have hne : (t == j) = false := beq_false_of_ne ht
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact qI _)
  simp only [beq_self_eq_true, ↓reduceIte] at h1
  exact qA h1 (qc _)

private lemma isInvMatQ_id (m : Nat) : IsInvMatQ m matIdQ :=
  ⟨matIdQ, qj m m matIdQ, qj m m matIdQ⟩

private lemma isInvMatQ_mul {m : Nat} {A B : MatQ}
    (hA : IsInvMatQ m A) (hB : IsInvMatQ m B) : IsInvMatQ m (matMulQ m A B) := by
  rcases hA with ⟨Ainv, hAA, hAiA⟩
  rcases hB with ⟨Binv, hBB, hBiB⟩
  refine ⟨matMulQ m Binv Ainv, ?_, ?_⟩
  · refine qG (qO A B _) ?_
    refine qG (qH (qR m m A)
      (qG (qp (qO B Binv Ainv))
        (qG (qH hBB (qR m m Ainv)) (qj m m Ainv)))) ?_
    exact hAA
  · refine qG (qO Binv Ainv _) ?_
    refine qG (qH (qR m m Binv)
      (qG (qp (qO Ainv A B))
        (qG (qH hAiA (qR m m B)) (qj m m B)))) ?_
    exact hBiB

private lemma isInvMatQ_of_isInvMatLoc {p m : Nat} {U : MatQ} (hU : IsInvMatLoc p m U) :
    IsInvMatQ m U := by
  rcases hU with ⟨_, Uinv, _, h1, h2⟩
  exact ⟨Uinv, h1, h2⟩

private lemma isLocIntMat_id {p m : Nat} (hp : IsPrimeNat p) : IsLocIntMat p m m matIdQ := by
  intro i j _ _
  unfold matIdQ
  by_cases h : (i == j) = true
  · simp [h, isLocInt_one hp]
  · simp [h, zU hp]

private lemma zp {p m k r : Nat} (hp : IsPrimeNat p) {A B : MatQ}
    (hA : IsLocIntMat p m k A) (hB : IsLocIntMat p k r B) :
    IsLocIntMat p m r (matMulQ k A B) := by
  intro i j hi hj
  apply isLocInt_sumRatQ hp
  intro t ht
  exact isLocInt_mul hp (hA i t hi ht) (hB t j ht hj)

private lemma isInvMatLoc_id {p m : Nat} (hp : IsPrimeNat p) : IsInvMatLoc p m matIdQ :=
  ⟨isLocIntMat_id hp, matIdQ, isLocIntMat_id hp, qj m m matIdQ, qj m m matIdQ⟩

private lemma isInvMatLoc_mul {p m : Nat} (hp : IsPrimeNat p) {A B : MatQ}
    (hA : IsInvMatLoc p m A) (hB : IsInvMatLoc p m B) :
    IsInvMatLoc p m (matMulQ m A B) := by
  rcases hA with ⟨hAl, Ainv, hAil, hAA, hAiA⟩
  rcases hB with ⟨hBl, Binv, hBil, hBB, hBiB⟩
  refine ⟨zp hp hAl hBl, matMulQ m Binv Ainv, zp hp hBil hAil, ?_, ?_⟩
  · refine qG (qO A B _) ?_
    refine qG (qH (qR m m A)
      (qG (qp (qO B Binv Ainv))
        (qG (qH hBB (qR m m Ainv)) (qj m m Ainv)))) ?_
    exact hAA
  · refine qG (qO Binv Ainv _) ?_
    refine qG (qH (qR m m Binv)
      (qG (qp (qO Ainv A B))
        (qG (qH hAiA (qR m m B)) (qj m m B)))) ?_
    exact hBiB

-- Matrix algebra over F_p

private lemma qt (p n : Nat) (f : Nat → Nat) : sumMod p n f % p = sumMod p n f := by
  cases n with
  | zero => exact Nat.zero_mod p
  | succ k => simp only [sumMod, Nat.mod_mod]

private lemma qx {p n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i % p = g i % p) : sumMod p n f = sumMod p n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumMod]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    rw [Nat.add_mod, h k (Nat.lt_succ_self k), ← Nat.add_mod]

private lemma sumMod_zero (p n : Nat) : sumMod p n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumMod, ih]

private lemma sumMod_prefix_of_zero {p m n : Nat} (hmn : m ≤ n) (f : Nat → Nat)
    (hz : ∀ i, m ≤ i → i < n → f i % p = 0) :
    sumMod p n f = sumMod p m f := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; rfl
    · have hle : m ≤ k := by omega
      simp only [sumMod]
      rw [ih hle (fun i hi1 hi2 => hz i hi1 (Nat.lt_succ_of_lt hi2))]
      rw [Nat.add_mod, hz k hle (Nat.lt_succ_self k), Nat.add_zero, Nat.mod_mod, qt]

private lemma sumMod_add (p n : Nat) (f g : Nat → Nat) :
    sumMod p n (fun i => (f i + g i) % p) = (sumMod p n f + sumMod p n g) % p := by
  induction n with
  | zero => simp [sumMod]
  | succ k ih =>
    simp only [sumMod]
    rw [ih]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_mod ((sumMod p k f + f k) % p), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega

private lemma sumMod_mul_left (p n c : Nat) (f : Nat → Nat) :
    (c * sumMod p n f) % p = sumMod p n (fun i => (c * f i) % p) := by
  induction n with
  | zero => simp [sumMod]
  | succ k ih =>
    simp only [sumMod]
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod, ih]

private lemma sumMod_mul_right (p n c : Nat) (f : Nat → Nat) :
    (sumMod p n f * c) % p = sumMod p n (fun i => (f i * c) % p) := by
  rw [Nat.mul_comm, sumMod_mul_left]
  apply qx
  intro i _; rw [Nat.mul_comm]

private lemma sumMod_comm (p m n : Nat) (f : Nat → Nat → Nat) :
    sumMod p m (fun i => sumMod p n (fun j => f i j)) =
    sumMod p n (fun j => sumMod p m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumMod, sumMod_zero]
  | succ k ih =>
    simp only [sumMod]
    rw [ih, ← sumMod_add]

private lemma sumMod_single {p n k : Nat} (hk : k < n) (f : Nat → Nat)
    (h0 : ∀ i, i < n → i ≠ k → f i % p = 0) :
    sumMod p n f = f k % p := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumMod]
    by_cases hkm : k = m
    · subst hkm
      have hz : sumMod p k f = 0 := by
        rw [← sumMod_zero p k]
        apply qx
        intro i hi
        exact h0 i (Nat.lt_succ_of_lt hi) (by omega)
      rw [hz, Nat.zero_add]
    · have hk' : k < m := by omega
      have hih := ih hk' (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne)
      rw [hih, Nat.add_mod, h0 m (Nat.lt_succ_self m) (Ne.symm hkm), Nat.add_zero, Nat.mod_mod, Nat.mod_mod]

private lemma exists_ne_zero_of_sumMod_ne_zero {p n : Nat} {f : Nat → Nat}
    (h : sumMod p n f ≠ 0) : ∃ i : Nat, i < n ∧ f i % p ≠ 0 := by
  induction n with
  | zero => exact absurd rfl h
  | succ k ih =>
    by_cases hk : f k % p = 0
    · have hprev : sumMod p k f ≠ 0 := by
        intro h0
        apply h
        simp only [sumMod, h0, Nat.zero_add, hk]
      rcases ih hprev with ⟨i, hi, hfi⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
    · exact ⟨k, Nat.lt_succ_self k, hk⟩

private lemma sumMod_replace {p n k : Nat} (hk : k < n) (f : Nat → Nat) (v : Nat) :
    (sumMod p n (fun i => if i == k then v else f i) + f k) % p = (sumMod p n f + v) % p := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumMod]
    by_cases hkm : k = m
    · subst hkm
      have hcongr : sumMod p k (fun i => if i == k then v else f i) = sumMod p k f := by
        apply qx
        intro i hi
        have hne : (i == k) = false := beq_false_of_ne (by omega)
        simp [hne]
      simp only [beq_self_eq_true, ↓reduceIte, hcongr]
      rw [Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1; omega
    · have hk' : k < m := by omega
      have hne : (m == k) = false := beq_false_of_ne (Ne.symm hkm)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hih := ih hk'
      rw [Nat.mod_add_mod, Nat.mod_add_mod]
      have hswap : (sumMod p m (fun i => if i == k then v else f i) + f m + f k) % p =
          ((sumMod p m (fun i => if i == k then v else f i) + f k) % p + f m) % p := by
        rw [Nat.mod_add_mod]; congr 1; omega
      rw [hswap, hih, Nat.mod_add_mod]
      congr 1; omega

private lemma sumMod_swap {p n a b : Nat} (hp : 0 < p) (ha : a < n) (hb : b < n) (f : Nat → Nat) :
    sumMod p n (fun i => f (swapIdx a b i)) = sumMod p n f := by
  by_cases hab : a = b
  · subst hab
    apply qx
    intro i _
    unfold swapIdx
    by_cases h : (i == a) = true
    · have hieq : i = a := eq_of_beq h
      subst hieq; simp
    · simp [h]
  · let g : Nat → Nat := fun i => if i == a then f b else f i
    have h1 := sumMod_replace (p := p) ha f (f b)
    have h2 := sumMod_replace (p := p) hb g (f a)
    have hgb : g b = f b := by
      simp only [g, beq_false_of_ne (Ne.symm hab), Bool.false_eq_true, ↓reduceIte]
    rw [hgb] at h2
    have hcongr : sumMod p n (fun i => f (swapIdx a b i)) =
        sumMod p n (fun i => if i == b then f a else g i) := by
      apply qx
      intro i _
      unfold swapIdx
      by_cases hia : i = a
      · subst hia; simp [g, beq_false_of_ne hab]
      · by_cases hib : i = b
        · subst hib; simp [beq_false_of_ne hia]
        · simp only [g, beq_false_of_ne hia, beq_false_of_ne hib, Bool.false_eq_true, ↓reduceIte]
    rw [hcongr]
    let x := sumMod p n (fun i => if i == b then f a else g i)
    let y := sumMod p n f
    let z := f b % p
    have hadd : (x + f b) % p = (y + f b) % p := h2.trans h1
    have hlt1 : x < p := by
      have : x % p = x := qt p n _
      rw [← this]; exact Nat.mod_lt _ hp
    have hlt2 : y < p := by
      have : y % p = y := qt p n _
      rw [← this]; exact Nat.mod_lt _ hp
    have hfb : z < p := Nat.mod_lt _ hp
    have h3 : (x + z) % p = (y + z) % p := by
      calc (x + z) % p = (x + f b) % p := Nat.add_mod_mod x (f b) p
        _ = (y + f b) % p := hadd
        _ = (y + z) % p := (Nat.add_mod_mod y (f b) p).symm
    change x = y
    by_cases hc1 : x + z < p
    · by_cases hc2 : y + z < p
      · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at h3; omega
      · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_sub_mod (by omega : p ≤ y + z),
            Nat.mod_eq_of_lt (by omega : y + z - p < p)] at h3; omega
    · by_cases hc2 : y + z < p
      · rw [Nat.mod_eq_sub_mod (by omega : p ≤ x + z), Nat.mod_eq_of_lt (by omega : x + z - p < p),
            Nat.mod_eq_of_lt hc2] at h3; omega
      · rw [Nat.mod_eq_sub_mod (by omega : p ≤ x + z), Nat.mod_eq_of_lt (by omega : x + z - p < p),
            Nat.mod_eq_sub_mod (by omega : p ≤ y + z), Nat.mod_eq_of_lt (by omega : y + z - p < p)] at h3; omega

private lemma zr (p m r : Nat) (A : MatFp) : MatEqFp p m r A A :=
  fun _ _ _ _ => rfl

private lemma ze {p m r : Nat} {A B : MatFp} (h : MatEqFp p m r A B) : MatEqFp p m r B A :=
  fun i j hi hj => (h i j hi hj).symm

private lemma qk {p m r : Nat} {A B C : MatFp}
    (h1 : MatEqFp p m r A B) (h2 : MatEqFp p m r B C) : MatEqFp p m r A C :=
  fun i j hi hj => (h1 i j hi hj).trans (h2 i j hi hj)

private lemma zJ {p m k r : Nat} {A₁ A₂ B₁ B₂ : MatFp}
    (hA : MatEqFp p m k A₁ A₂) (hB : MatEqFp p k r B₁ B₂) :
    MatEqFp p m r (matMulFp p k A₁ B₁) (matMulFp p k A₂ B₂) := by
  intro i j hi hj
  simp only [matMulFp, qt]
  apply qx
  intro t ht
  rw [Nat.mod_mod, Nat.mod_mod, Nat.mul_mod, hA i t hi ht, hB t j ht hj, ← Nat.mul_mod]

private lemma zZ {p m k r s : Nat} (A B C : MatFp) :
    MatEqFp p m s (matMulFp p r (matMulFp p k A B) C) (matMulFp p k A (matMulFp p r B C)) := by
  intro i j _ _
  simp only [matMulFp, qt]
  have h1 : sumMod p r (fun t => (sumMod p k (fun u => (A i u * B u t) % p) * C t j) % p) =
      sumMod p r (fun t => sumMod p k (fun u => ((A i u * B u t) % p * C t j) % p)) := by
    apply qx
    intro t _
    rw [Nat.mod_mod, sumMod_mul_right, qt]
  have h2 := sumMod_comm p r k (fun t u => ((A i u * B u t) % p * C t j) % p)
  have h3 : sumMod p k (fun u => sumMod p r (fun t => ((A i u * B u t) % p * C t j) % p)) =
      sumMod p k (fun u => sumMod p r (fun t => (A i u * ((B u t * C t j) % p)) % p)) := by
    apply qx
    intro u _
    rw [qt, qt]
    apply qx
    intro t _
    rw [Nat.mod_mod, Nat.mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  have h4 : sumMod p k (fun u => sumMod p r (fun t => (A i u * ((B u t * C t j) % p)) % p)) =
      sumMod p k (fun u => (A i u * sumMod p r (fun t => (B u t * C t j) % p)) % p) := by
    apply qx
    intro u _
    rw [Nat.mod_mod, sumMod_mul_left, qt]
  exact h1.trans (h2.trans (h3.trans h4))

private lemma matEqFp_id_mul (p m r : Nat) (A : MatFp) :
    MatEqFp p m r (matMulFp p m (matIdFp p) A) A := by
  intro i j hi _
  simp only [matMulFp, matIdFp, qt]
  have h1 := sumMod_single (p := p) hi (fun t => ((if i == t then 1 % p else 0) * A t j) % p) (by
    intro t _ ht
    have hne : (i == t) = false := beq_false_of_ne (Ne.symm ht)
    simp [hne])
  simp only [beq_self_eq_true, ↓reduceIte] at h1
  rw [h1, Nat.mod_mod, Nat.mod_mul_mod, Nat.one_mul]

private lemma matEqFp_mul_id (p m r : Nat) (A : MatFp) :
    MatEqFp p m r (matMulFp p r A (matIdFp p)) A := by
  intro i j _ hj
  simp only [matMulFp, matIdFp, qt]
  have h1 := sumMod_single (p := p) hj (fun t => (A i t * (if t == j then 1 % p else 0)) % p) (by
    intro t _ ht
    have hne : (t == j) = false := beq_false_of_ne ht
    simp [hne])
  simp only [beq_self_eq_true, ↓reduceIte] at h1
  rw [h1, Nat.mod_mod, Nat.mul_mod_mod, Nat.mul_one]

private lemma redModMat_congr {p m r : Nat} (hp : IsPrimeNat p) {A B : MatQ}
    (hA : IsLocIntMat p m r A) (hAB : MatEqQ m r A B) :
    MatEqFp p m r (redModMat p A) (redModMat p B) := by
  intro i j hi hj
  unfold redModMat
  rw [redMod_congr hp (hAB i j hi hj) (hA i j hi hj)]

private lemma redModMat_id {p m : Nat} (hp : IsPrimeNat p) :
    MatEqFp p m m (redModMat p matIdQ) (matIdFp p) := by
  intro i j _ _
  unfold redModMat matIdQ matIdFp
  by_cases h : (i == j) = true
  · simp only [h, ↓reduceIte]
    have h1 : redMod p 1 = 1 % p := by
      change redMod p (RatQ.ofInt ((p ^ 0 : Nat) : Int)) = 1 % p
      rw [redMod_pow hp]; simp
    rw [h1, Nat.mod_mod]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have h0 : redMod p 0 = 0 := zd hp 0
    rw [h0]

private lemma redModMat_mul {p m k r : Nat} (hp : IsPrimeNat p) {A B : MatQ}
    (hA : IsLocIntMat p m k A) (hB : IsLocIntMat p k r B) :
    MatEqFp p m r (redModMat p (matMulQ k A B)) (matMulFp p k (redModMat p A) (redModMat p B)) := by
  intro i j hi hj
  unfold redModMat matMulQ matMulFp
  rw [redMod_sumRatQ hp (fun t ht => isLocInt_mul hp (hA i t hi ht) (hB t j ht hj))]
  rw [qt, qt]
  apply qx
  intro t ht
  rw [redMod_mul hp (hA i t hi ht) (hB t j ht hj)]

private lemma isInvMatFp_of_isInvMatLoc {p m : Nat} (hp : IsPrimeNat p) {U : MatQ}
    (hU : IsInvMatLoc p m U) : IsInvMatFp p m (redModMat p U) := by
  rcases hU with ⟨hUl, Uinv, hUil, h1, h2⟩
  refine ⟨redModMat p Uinv, ?_, ?_⟩
  · refine qk (ze (redModMat_mul hp hUl hUil)) ?_
    exact qk (redModMat_congr hp (zp hp hUl hUil) h1) (redModMat_id hp)
  · refine qk (ze (redModMat_mul hp hUil hUl)) ?_
    exact qk (redModMat_congr hp (zp hp hUil hUl) h2) (redModMat_id hp)

-- Constructive Rank Uniqueness over Q via Schur Complement

private lemma no_surj_smaller_Q : ∀ (k l : Nat) (A B : MatQ),
    MatEqQ k k (matMulQ l A B) matIdQ → k ≤ l := by
  intro k
  induction k with
  | zero => intro l _ _ _; exact Nat.zero_le l
  | succ k ih =>
    intro l A B hAB
    cases l with
    | zero =>
      have h00 := hAB 0 0 (Nat.succ_pos k) (Nat.succ_pos k)
      change ratEq 0 1 at h00
      have : (0 : Int) * (1 : Int) = (1 : Int) * (1 : Int) := h00
      omega
    | succ l' =>
      have h00 : ¬ ratEq (sumRatQ (l' + 1) (fun t => A 0 t * B t 0)) 0 := by
        intro h0
        have heq := qA (qF h0) (hAB 0 0 (Nat.succ_pos k) (Nat.succ_pos k))
        change ratEq 0 1 at heq
        have : (0 : Int) * (1 : Int) = (1 : Int) * (1 : Int) := heq
        omega
      rcases exists_ne_zero_of_sumRatQ_ne_zero h00 with ⟨t₀, ht₀, hnz_prod⟩
      have hA_nz : ¬ ratEq (A 0 t₀) 0 := by
        intro h0; exact hnz_prod (qA (qE h0 (qB _)) (qL _))
      let A' : MatQ := fun i t => A i (swapIdx t₀ l' t)
      let B' : MatQ := fun t j => B (swapIdx t₀ l' t) j
      have hA'B' : MatEqQ (k + 1) (k + 1) (matMulQ (l' + 1) A' B') matIdQ := by
        intro i j hi hj
        exact qA (sumRatQ_swap ht₀ (Nat.lt_succ_self l') (fun t => A i t * B t j))
          (hAB i j hi hj)
      have hc_nz : ¬ ratEq (A' 0 l') 0 := by
        have hsw : swapIdx t₀ l' l' = t₀ := by
          unfold swapIdx
          by_cases h : (l' == t₀) = true
          · have heq : l' = t₀ := eq_of_beq h
            subst heq; simp
          · simp [h]
        change ¬ ratEq (A 0 (swapIdx t₀ l' l')) 0
        rw [hsw]; exact hA_nz
      let cInv : RatQ := ratInv (A' 0 l')
      have hcInv : ratEq (A' 0 l' * cInv) 1 := ratEq_mul_inv hc_nz
      let A'' : MatQ := fun i t => A' (i + 1) t - (A' (i + 1) l' * cInv) * A' 0 t
      let B'' : MatQ := fun t j => B' t (j + 1)
      have hA''B'' : MatEqQ k k (matMulQ l' A'' B'') matIdQ := by
        intro i j hi hj
        have hrow : ratEq (sumRatQ (l' + 1) (fun t => A' (i + 1) t * B' t (j + 1))) (matIdQ i j) := by
          have h := hA'B' (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
          have hid : matIdQ (i + 1) (j + 1) = matIdQ i j := by
            unfold matIdQ
            by_cases hij : i = j
            · subst hij; simp
            · simp [beq_false_of_ne hij, beq_false_of_ne (by omega : i + 1 ≠ j + 1)]
          rw [hid] at h; exact h
        have hzero : ratEq (sumRatQ (l' + 1) (fun t => A' 0 t * B' t (j + 1))) 0 := by
          have h := hA'B' 0 (j + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hj)
          have hid : matIdQ 0 (j + 1) = 0 := by
            unfold matIdQ; simp [beq_false_of_ne (by omega : 0 ≠ j + 1)]
          rw [hid] at h; exact h
        simp only [sumRatQ] at hrow hzero
        have hsum1 : ratEq (sumRatQ l' (fun t => A' (i + 1) t * B' t (j + 1)))
            (matIdQ i j - A' (i + 1) l' * B' l' (j + 1)) := by
          have hsub := qW hrow (qB (A' (i + 1) l' * B' l' (j + 1)))
          exact qA (qF ratEq_add_sub_cancel) hsub
        have hsum0 : ratEq (sumRatQ l' (fun t => A' 0 t * B' t (j + 1)))
            (-(A' 0 l' * B' l' (j + 1))) := by
          have hsub := qW hzero (qB (A' 0 l' * B' l' (j + 1)))
          exact qA (qF ratEq_add_sub_cancel) (qA hsub (zk _))
        let α := A' (i + 1) l' * cInv
        have hexpand : ratEq (sumRatQ l' (fun t => A'' i t * B'' t j))
            (sumRatQ l' (fun t => A' (i + 1) t * B' t (j + 1)) -
              α * sumRatQ l' (fun t => A' 0 t * B' t (j + 1))) := by
          have hs1 : ratEq (sumRatQ l' (fun t => A'' i t * B'' t j))
              (sumRatQ l' (fun t => A' (i + 1) t * B' t (j + 1) - α * (A' 0 t * B' t (j + 1)))) := by
            apply qD
            intro t _
            refine qA (qz _ _ _) ?_
            exact qC (qB _)
              (qA (zg _ _) (ratEq_neg_congr (qM _ _ _)))
          refine qA hs1 ?_
          exact qA (sumRatQ_sub l' _ _)
            (qW (qB _) (qF (qn l' α _)))
        have hterm2 : ratEq (α * (-(A' 0 l' * B' l' (j + 1))))
            (-(A' (i + 1) l' * B' l' (j + 1))) := by
          refine qA (ratEq_mul_neg _ _) (ratEq_neg_congr ?_)
          have ha1 : ratEq ((A' (i + 1) l' * cInv) * (A' 0 l' * B' l' (j + 1)))
              ((A' (i + 1) l' * (A' 0 l' * cInv)) * B' l' (j + 1)) := by
            refine qA (qF (qM _ _ _)) ?_
            refine qE ?_ (qB _)
            exact qA (qM _ _ _)
              (qE (qB _) (qU _ _))
          exact qA ha1 (qE
            (qA (qE (qB _) hcInv) (qc _)) (qB _))
        refine qA hexpand ?_
        refine qA (qW hsum1
          (qA (qE (qB α) hsum0) hterm2)) ?_
        refine qA (qC (qB _) (ratEq_neg_neg _)) ?_
        exact ratEq_sub_add
      have hle := ih l' A'' B'' hA''B''
      omega

private lemma matRankQ_le_of_eq {m r ρ₁ ρ₂ : Nat} {M : MatQ}
    (h1 : MatRankQ m r M ρ₁) (h2 : MatRankQ m r M ρ₂) : ρ₁ ≤ ρ₂ := by
  rcases h1 with ⟨hρ1m, hρ1r, U₁, V₁, _, _, hM1⟩
  rcases h2 with ⟨hρ2m, hρ2r, U₂, V₂, hU₂, hV₂, hM2⟩
  rcases hU₂ with ⟨U₂inv, _, hU₂L⟩
  rcases hV₂ with ⟨V₂inv, hV₂R, _⟩
  let P := matMulQ m U₁ U₂inv
  let Q := matMulQ r V₂inv V₁
  have hdiag : MatEqQ m r (matMulQ r (matMulQ m P (diagIdQ ρ₂)) Q) (diagIdQ ρ₁) := by
    have hstep1 : MatEqQ m r (matMulQ m P (diagIdQ ρ₂)) (matMulQ r (matMulQ m U₁ M) V₂) := by
      refine qG (qH (qR m m P) (qp hM2)) ?_
      refine qG (qO U₁ U₂inv _) ?_
      refine qG (qH (qR m m U₁)
        (qG (qp (qO U₂inv (matMulQ m U₂ M) V₂))
          (qH
            (qG (qp (qO U₂inv U₂ M))
              (qG (qH hU₂L (qR m r M)) (qj m r M)))
            (qR r r V₂)))) ?_
      exact qp (qO U₁ M V₂)
    refine qG (qH hstep1 (qR r r Q)) ?_
    refine qG (qO (matMulQ m U₁ M) V₂ Q) ?_
    refine qG (qH (qR m r _)
      (qG (qp (qO V₂ V₂inv V₁))
        (qG (qH hV₂R (qR r r V₁)) (qj r r V₁)))) ?_
    exact hM1
  have hPQ : MatEqQ ρ₁ ρ₁ (matMulQ ρ₂ P Q) matIdQ := by
    intro i j hi hj
    have hEntry := hdiag i j (Nat.lt_of_lt_of_le hi hρ1m) (Nat.lt_of_lt_of_le hj hρ1r)
    have hdiag_eq : diagIdQ ρ₁ i j = matIdQ i j := by
      unfold diagIdQ matIdQ
      simp [hi]
    rw [hdiag_eq] at hEntry
    have hleft : ratEq (matMulQ r (matMulQ m P (diagIdQ ρ₂)) Q i j) (matMulQ ρ₂ P Q i j) := by
      simp only [matMulQ]
      have hterm : ∀ t, t < r → ratEq (sumRatQ m (fun u => P i u * diagIdQ ρ₂ u t) * Q t j)
          (if t < ρ₂ then P i t * Q t j else 0) := by
        intro t _
        by_cases ht : t < ρ₂
        · simp only [ht, ↓reduceIte]
          have hs := qX (Nat.lt_of_lt_of_le ht hρ2m) (fun u => P i u * diagIdQ ρ₂ u t) (by
            intro u _ hne
            unfold diagIdQ
            simp only [beq_false_of_ne hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact qI _)
          unfold diagIdQ at hs
          simp only [beq_self_eq_true, Bool.true_and, ht, decide_true, ↓reduceIte] at hs
          exact qE (qA hs (qc _)) (qB _)
        · simp only [ht, ↓reduceIte]
          have hz : ratEq (sumRatQ m (fun u => P i u * diagIdQ ρ₂ u t)) 0 := by
            refine qA (qD (g := fun _ => 0) ?_) (qa m)
            intro u _
            unfold diagIdQ
            by_cases hut : u = t
            · subst hut; simp only [beq_self_eq_true, Bool.true_and, ht, decide_false,
                Bool.false_eq_true, ↓reduceIte]; exact qI _
            · simp only [beq_false_of_ne hut, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact qI _
          exact qA (qE hz (qB _)) (qL _)
      refine qA (qD hterm) ?_
      refine qA (qo hρ2r _ (fun t ht _ => by
        have hnot : ¬ t < ρ₂ := by omega
        simp [hnot, qB])) ?_
      exact qD (fun t ht => by simp [ht, qB])
    exact qA (qF hleft) hEntry
  exact no_surj_smaller_Q ρ₁ ρ₂ P Q hPQ

private lemma matRankQ_unique {m r ρ₁ ρ₂ : Nat} {M : MatQ}
    (h1 : MatRankQ m r M ρ₁) (h2 : MatRankQ m r M ρ₂) : ρ₁ = ρ₂ :=
  Nat.le_antisymm (matRankQ_le_of_eq h1 h2) (matRankQ_le_of_eq h2 h1)

-- Constructive Rank Uniqueness over F_p via Schur Complement

private lemma no_surj_smaller_Fp {p : Nat} (hp : IsPrimeNat p) : ∀ (k l : Nat) (A B : MatFp),
    MatEqFp p k k (matMulFp p l A B) (matIdFp p) → k ≤ l := by
  intro k
  induction k with
  | zero => intro l _ _ _; exact Nat.zero_le l
  | succ k ih =>
    intro l A B hAB
    have hp_pos : 0 < p := by have := hp.1; omega
    have h1mod : 1 % p ≠ 0 := by
      rw [Nat.mod_eq_of_lt (by have := hp.1; omega)]; omega
    cases l with
    | zero =>
      have h00 := hAB 0 0 (Nat.succ_pos k) (Nat.succ_pos k)
      simp only [matMulFp, sumMod, matIdFp, beq_self_eq_true, ↓reduceIte, Nat.zero_mod, Nat.mod_mod] at h00
      exact absurd h00.symm h1mod
    | succ l' =>
      have h00_ne : sumMod p (l' + 1) (fun t => (A 0 t * B t 0) % p) ≠ 0 := by
        have h00 := hAB 0 0 (Nat.succ_pos k) (Nat.succ_pos k)
        simp only [matMulFp, matIdFp, beq_self_eq_true, ↓reduceIte, qt, Nat.mod_mod] at h00
        rw [h00]; exact h1mod
      rcases exists_ne_zero_of_sumMod_ne_zero h00_ne with ⟨t₀, ht₀, hnz⟩
      have hA_ndvd : ¬ p ∣ A 0 t₀ := by
        intro hd
        apply hnz
        rw [Nat.mod_mod]
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hd (B t₀ 0))
      let A' : MatFp := fun i t => A i (swapIdx t₀ l' t)
      let B' : MatFp := fun t j => B (swapIdx t₀ l' t) j
      have hA'B' : MatEqFp p (k + 1) (k + 1) (matMulFp p (l' + 1) A' B') (matIdFp p) := by
        intro i j hi hj
        simp only [matMulFp, qt]
        rw [sumMod_swap hp_pos ht₀ (Nat.lt_succ_self l') (fun t => (A i t * B t j) % p)]
        have h := hAB i j hi hj
        simp only [matMulFp, qt] at h
        exact h
      have hsw : swapIdx t₀ l' l' = t₀ := by
        unfold swapIdx
        by_cases h : (l' == t₀) = true
        · have heq : l' = t₀ := eq_of_beq h
          subst heq; simp
        · simp [h]
      have hc_ndvd : ¬ p ∣ A' 0 l' := by
        change ¬ p ∣ A 0 (swapIdx t₀ l' l'); rw [hsw]; exact hA_ndvd
      let cInv : Nat := powMod p (A' 0 l' % p) (p - 2)
      have hcInv : (A' 0 l' * cInv) % p = 1 % p := fermat_inv_mod hp hc_ndvd
      let A'' : MatFp := fun i t =>
        (A' (i + 1) t + (p - (A' (i + 1) l' * cInv % p * A' 0 t) % p)) % p
      let B'' : MatFp := fun t j => B' t (j + 1)
      have hA''B'' : MatEqFp p k k (matMulFp p l' A'' B'') (matIdFp p) := by
        intro i j hi hj
        have hrow := hA'B' (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
        have hzero := hA'B' 0 (j + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hj)
        have hid1 : matIdFp p (i + 1) (j + 1) = matIdFp p i j := by
          unfold matIdFp
          by_cases hij : i = j
          · subst hij; simp
          · simp [beq_false_of_ne hij, beq_false_of_ne (by omega : i + 1 ≠ j + 1)]
        have hid0 : matIdFp p 0 (j + 1) = 0 := by
          unfold matIdFp; simp [beq_false_of_ne (by omega : 0 ≠ j + 1)]
        rw [hid1] at hrow
        rw [hid0] at hzero
        simp only [matMulFp, sumMod, qt, Nat.zero_mod] at hrow hzero ⊢
        let α := (A' (i + 1) l' * cInv) % p
        let S1 := sumMod p l' (fun t => (A' (i + 1) t * B' t (j + 1)) % p)
        let S0 := sumMod p l' (fun t => (A' 0 t * B' t (j + 1)) % p)
        have hsum_add : (sumMod p l' (fun t => (A'' i t * B'' t j) % p) + (α * S0) % p) % p = S1 % p := by
          rw [sumMod_mul_left, ← sumMod_add, qt]
          apply qx
          intro t _
          rw [Nat.mod_mod]
          let u := (α * A' 0 t) % p
          have hu_le : u ≤ p := Nat.le_of_lt (Nat.mod_lt _ hp_pos)
          calc ((A'' i t * B' t (j + 1)) % p + (α * ((A' 0 t * B' t (j + 1)) % p)) % p) % p
              = ((A' (i + 1) t + (p - u)) * B' t (j + 1) + u * B' t (j + 1)) % p := by
                rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod]
                have hleft : (A'' i t * B' t (j + 1)) % p = ((A' (i + 1) t + (p - u)) * B' t (j + 1)) % p := by
                  exact Nat.mod_mul_mod _ _ _
                have hright : (α * ((A' 0 t * B' t (j + 1)) % p)) % p = (u * B' t (j + 1)) % p := by
                  rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod]
                rw [hleft, hright, ← Nat.add_mod]
            _ = (A' (i + 1) t * B' t (j + 1) + p * B' t (j + 1)) % p := by
                congr 1
                rw [Nat.add_mul, Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hu_le]
            _ = (A' (i + 1) t * B' t (j + 1)) % p % p := by
                rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
        have hzero_mul : ((α * S0) % p + (A' (i + 1) l' * B' l' (j + 1)) % p) % p = 0 := by
          have hzero' : (S0 + (A' 0 l' * B' l' (j + 1)) % p) % p = 0 := by
            rw [Nat.mod_mod] at hzero; exact hzero
          have h0 : (α * (S0 + (A' 0 l' * B' l' (j + 1)) % p)) % p = 0 := by
            rw [← Nat.mul_mod_mod, hzero', Nat.mul_zero, Nat.zero_mod]
          rw [Nat.mul_add, Nat.add_mod] at h0
          have hterm : (α * ((A' 0 l' * B' l' (j + 1)) % p)) % p = (A' (i + 1) l' * B' l' (j + 1)) % p := by
            calc (α * ((A' 0 l' * B' l' (j + 1)) % p)) % p
                = ((A' (i + 1) l' * cInv) * (A' 0 l' * B' l' (j + 1))) % p := by
                  rw [Nat.mul_mod_mod, Nat.mod_mul_mod]
              _ = ((A' (i + 1) l' * B' l' (j + 1)) * (A' 0 l' * cInv)) % p := by
                  congr 1; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              _ = ((A' (i + 1) l' * B' l' (j + 1)) * ((A' 0 l' * cInv) % p)) % p := (Nat.mul_mod_mod _ _ _).symm
              _ = ((A' (i + 1) l' * B' l' (j + 1)) * (1 % p)) % p := by rw [hcInv]
              _ = (A' (i + 1) l' * B' l' (j + 1)) % p := by rw [Nat.mul_mod_mod, Nat.mul_one]
          rw [hterm] at h0
          exact h0
        have hfinal : sumMod p l' (fun t => (A'' i t * B'' t j) % p) % p =
            (S1 + (A' (i + 1) l' * B' l' (j + 1)) % p) % p := by
          calc sumMod p l' (fun t => (A'' i t * B'' t j) % p) % p
              = (sumMod p l' (fun t => (A'' i t * B'' t j) % p) +
                  ((α * S0) % p + (A' (i + 1) l' * B' l' (j + 1)) % p) % p) % p := by
                rw [hzero_mul, Nat.add_zero]
            _ = ((sumMod p l' (fun t => (A'' i t * B'' t j) % p) + (α * S0) % p) % p +
                  (A' (i + 1) l' * B' l' (j + 1)) % p) % p := by
                rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
            _ = (S1 % p + (A' (i + 1) l' * B' l' (j + 1)) % p) % p := by rw [hsum_add]
            _ = (S1 + (A' (i + 1) l' * B' l' (j + 1)) % p) % p := Nat.mod_add_mod _ _ _
        rw [← qt, hfinal]
        rw [Nat.mod_mod] at hrow
        exact hrow
      have hle := ih l' A'' B'' hA''B''
      omega

private lemma matRankFp_le_of_eq {p m r ρ₁ ρ₂ : Nat} (hp : IsPrimeNat p) {M : MatFp}
    (h1 : MatRankFp p m r M ρ₁) (h2 : MatRankFp p m r M ρ₂) : ρ₁ ≤ ρ₂ := by
  rcases h1 with ⟨hρ1m, hρ1r, U₁, V₁, _, _, hM1⟩
  rcases h2 with ⟨hρ2m, hρ2r, U₂, V₂, hU₂, hV₂, hM2⟩
  rcases hU₂ with ⟨U₂inv, _, hU₂L⟩
  rcases hV₂ with ⟨V₂inv, hV₂R, _⟩
  let P := matMulFp p m U₁ U₂inv
  let Q := matMulFp p r V₂inv V₁
  have hdiag : MatEqFp p m r (matMulFp p r (matMulFp p m P (diagIdFp p ρ₂)) Q) (diagIdFp p ρ₁) := by
    have hstep1 : MatEqFp p m r (matMulFp p m P (diagIdFp p ρ₂))
        (matMulFp p r (matMulFp p m U₁ M) V₂) := by
      refine qk (zJ (zr p m m P) (ze hM2)) ?_
      refine qk (zZ U₁ U₂inv _) ?_
      refine qk (zJ (zr p m m U₁)
        (qk (ze (zZ U₂inv (matMulFp p m U₂ M) V₂))
          (zJ
            (qk (ze (zZ U₂inv U₂ M))
              (qk (zJ hU₂L (zr p m r M)) (matEqFp_id_mul p m r M)))
            (zr p r r V₂)))) ?_
      exact ze (zZ U₁ M V₂)
    refine qk (zJ hstep1 (zr p r r Q)) ?_
    refine qk (zZ (matMulFp p m U₁ M) V₂ Q) ?_
    refine qk (zJ (zr p m r _)
      (qk (ze (zZ V₂ V₂inv V₁))
        (qk (zJ hV₂R (zr p r r V₁)) (matEqFp_id_mul p r r V₁)))) ?_
    exact hM1
  have hPQ : MatEqFp p ρ₁ ρ₁ (matMulFp p ρ₂ P Q) (matIdFp p) := by
    intro i j hi hj
    have hEntry := hdiag i j (Nat.lt_of_lt_of_le hi hρ1m) (Nat.lt_of_lt_of_le hj hρ1r)
    have hdiag_eq : diagIdFp p ρ₁ i j = matIdFp p i j := by
      unfold diagIdFp matIdFp
      simp [hi]
    rw [hdiag_eq] at hEntry
    have hleft : matMulFp p r (matMulFp p m P (diagIdFp p ρ₂)) Q i j % p =
        matMulFp p ρ₂ P Q i j % p := by
      simp only [matMulFp, qt]
      have hterm : ∀ t, t < r →
          (sumMod p m (fun u => (P i u * diagIdFp p ρ₂ u t) % p) * Q t j) % p % p =
          (if t < ρ₂ then (P i t * Q t j) % p else 0) % p := by
        intro t _
        rw [Nat.mod_mod]
        by_cases ht : t < ρ₂
        · simp only [ht, ↓reduceIte, Nat.mod_mod]
          have hs := sumMod_single (p := p) (Nat.lt_of_lt_of_le ht hρ2m)
            (fun u => (P i u * diagIdFp p ρ₂ u t) % p) (by
            intro u _ hne
            unfold diagIdFp
            simp [beq_false_of_ne hne])
          have hdiag_t : diagIdFp p ρ₂ t t = 1 % p := by
            unfold diagIdFp; simp [ht]
          rw [hdiag_t] at hs
          rw [hs, Nat.mod_mod, Nat.mul_mod_mod, Nat.mul_one, Nat.mod_mul_mod]
        · simp only [ht, ↓reduceIte, Nat.zero_mod]
          have hz : sumMod p m (fun u => (P i u * diagIdFp p ρ₂ u t) % p) = 0 := by
            rw [← sumMod_zero p m]
            apply qx
            intro u _
            unfold diagIdFp
            by_cases hut : u = t
            · subst hut; simp [ht]
            · simp [beq_false_of_ne hut]
          rw [hz, Nat.zero_mul, Nat.zero_mod]
      rw [qx hterm]
      rw [sumMod_prefix_of_zero hρ2r _ (fun t ht _ => by
        have hnot : ¬ t < ρ₂ := by omega
        simp [hnot])]
      apply qx
      intro t ht
      simp [ht]
    exact hleft.symm.trans hEntry
  exact no_surj_smaller_Fp hp ρ₁ ρ₂ P Q hPQ

private lemma matRankFp_unique {p m r ρ₁ ρ₂ : Nat} (hp : IsPrimeNat p) {M : MatFp}
    (h1 : MatRankFp p m r M ρ₁) (h2 : MatRankFp p m r M ρ₂) : ρ₁ = ρ₂ :=
  Nat.le_antisymm (matRankFp_le_of_eq hp h1 h2) (matRankFp_le_of_eq hp h2 h1)

end MatrixAlgebraAndRank

section SmithNormalForm

private def powP (p e : Nat) : RatQ :=
  RatQ.ofInt ((p ^ e : Nat) : Int)

private def powPInv (p e : Nat) : RatQ :=
  ratInv (powP p e)

private lemma powP_ne_zero {p : Nat} (hp : IsPrimeNat p) (e : Nat) : ¬ ratEq (powP p e) 0 := by
  rw [zO]
  have hpos : 0 < p ^ e := Nat.pow_pos (by have := hp.1; omega)
  change ((p ^ e : Nat) : Int) ≠ 0
  exact_mod_cast Nat.ne_of_gt hpos

private lemma powP_mul_inv {p : Nat} (hp : IsPrimeNat p) (e : Nat) :
    ratEq (powP p e * powPInv p e) 1 :=
  ratEq_mul_inv (powP_ne_zero hp e)

private lemma powP_add {p : Nat} (a b : Nat) :
    ratEq (powP p (a + b)) (powP p a * powP p b) := by
  unfold powP
  rw [Nat.pow_add, Int.natCast_mul]
  exact qF (qZ _ _)

private def zK (p e : Nat) (x : RatQ) : Prop :=
  IsLocInt p (x * powPInv p e)

private lemma divByPowP_of_ratEq {p e : Nat} (hp : IsPrimeNat p) {x y : RatQ}
    (hxy : ratEq x y) (hx : zK p e x) : zK p e y :=
  za hp (qE hxy (qB _)) hx

private lemma divByPowP_zero {p e : Nat} (hp : IsPrimeNat p) : zK p e 0 :=
  za hp (qF (qL _)) (zU hp)

private lemma divByPowP_neg {p e : Nat} (hp : IsPrimeNat p) {x : RatQ}
    (hx : zK p e x) : zK p e (-x) :=
  za hp (qF (zg _ _)) (isLocInt_neg hp hx)

private lemma divByPowP_add {p e : Nat} (hp : IsPrimeNat p) {x y : RatQ}
    (hx : zK p e x) (hy : zK p e y) : zK p e (x + y) :=
  za hp (qF (qz _ _ _)) (isLocInt_add hp hx hy)

private lemma divByPowP_sub {p e : Nat} (hp : IsPrimeNat p) {x y : RatQ}
    (hx : zK p e x) (hy : zK p e y) : zK p e (x - y) :=
  divByPowP_add hp hx (divByPowP_neg hp hy)

private lemma divByPowP_mul_left {p e : Nat} (hp : IsPrimeNat p) {c x : RatQ}
    (hc : IsLocInt p c) (hx : zK p e x) : zK p e (c * x) :=
  za hp (qF (qM c x (powPInv p e))) (isLocInt_mul hp hc hx)

private lemma divByPowP_mul_right {p e : Nat} (hp : IsPrimeNat p) {x c : RatQ}
    (hx : zK p e x) (hc : IsLocInt p c) : zK p e (x * c) :=
  divByPowP_of_ratEq hp (qU c x) (divByPowP_mul_left hp hc hx)

private lemma divByPowP_of_ge_valP {p e : Nat} (hp : IsPrimeNat p) {x : RatQ}
    (hx : IsLocInt p x) (hnz : ¬ ratEq x 0) (hle : e ≤ valP p x) : zK p e x := by
  rcases valP_factorization hp hx hnz with ⟨u, hu, _, _, hfac⟩
  have hsplit : valP p x = (valP p x - e) + e := by omega
  have hpow : ratEq (powP p (valP p x)) (powP p (valP p x - e) * powP p e) := by
    have h := powP_add (p := p) (valP p x - e) e
    rw [← hsplit] at h; exact h
  have hmul : ratEq (x * powPInv p e) (powP p (valP p x - e) * u) := by
    refine qA (qE hfac (qB _)) ?_
    refine qA (qE (qE hpow (qB u)) (qB _)) ?_
    have hrearr : ratEq (((powP p (valP p x - e) * powP p e) * u) * powPInv p e)
        ((powP p (valP p x - e) * u) * (powP p e * powPInv p e)) := by
      refine qA (qM _ _ _) ?_
      refine qA (qE (qB _) (qU u _)) ?_
      refine qA (qF (qM _ _ _)) ?_
      refine qA (qE (qM _ _ _) (qB _)) ?_
      refine qA (qM _ _ _) ?_
      refine qA (qE (qB _) (qU _ u)) ?_
      refine qA (qF (qM _ _ _)) ?_
      exact qE (qB _) (qB _)
    exact qA hrearr (qA (qE (qB _) (powP_mul_inv hp e)) (qc _))
  exact za hp (qF hmul) (isLocInt_mul hp (zF hp _) hu)

private def isZeroQ (x : RatQ) : Bool :=
  x.num == 0

private lemma isZeroQ_iff (x : RatQ) : isZeroQ x = true ↔ ratEq x 0 := by
  unfold isZeroQ
  rw [zO]
  constructor
  · intro h; exact eq_of_beq h
  · intro h; rw [h]; rfl

private def zn (p : Nat) (M : MatQ) (i : Nat) : Nat → Option Nat
  | 0 => none
  | r + 1 =>
    let prev := zn p M i r
    if isZeroQ (M i r) then prev
    else
      match prev with
      | none => some r
      | some j => if valP p (M i r) < valP p (M i j) then some r else some j

private lemma findMinRow_none {p : Nat} {M : MatQ} {i r : Nat}
    (h : zn p M i r = none) : ∀ j, j < r → ratEq (M i j) 0 := by
  induction r with
  | zero => intro j hj; omega
  | succ k ih =>
    unfold zn at h
    by_cases hz : isZeroQ (M i k) = true
    · simp only [hz, ↓reduceIte] at h
      intro j hj
      by_cases hjk : j = k
      · subst hjk; exact (isZeroQ_iff _).mp hz
      · exact ih h j (by omega)
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      cases hpv : zn p M i k with
      | none => rw [hpv] at h; cases h
      | some j₀ =>
        rw [hpv] at h
        by_cases hlt : valP p (M i k) < valP p (M i j₀)
        · simp [hlt] at h
        · simp [hlt] at h

private lemma findMinRow_some {p : Nat} {M : MatQ} {i r j₀ : Nat}
    (h : zn p M i r = some j₀) :
    j₀ < r ∧ ¬ ratEq (M i j₀) 0 ∧ ∀ j, j < r → ¬ ratEq (M i j) 0 → valP p (M i j₀) ≤ valP p (M i j) := by
  induction r generalizing j₀ with
  | zero => unfold zn at h; cases h
  | succ k ih =>
    unfold zn at h
    by_cases hz : isZeroQ (M i k) = true
    · simp only [hz, ↓reduceIte] at h
      rcases ih h with ⟨hj0, hnz, hmin⟩
      refine ⟨Nat.lt_succ_of_lt hj0, hnz, ?_⟩
      intro j hj hnzj
      by_cases hjk : j = k
      · subst hjk; exact absurd ((isZeroQ_iff _).mp hz) hnzj
      · exact hmin j (by omega) hnzj
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      have hnz_k : ¬ ratEq (M i k) 0 := fun h0 => hz ((isZeroQ_iff _).mpr h0)
      cases hpv : zn p M i k with
      | none =>
        rw [hpv] at h; cases h
        refine ⟨Nat.lt_succ_self k, hnz_k, ?_⟩
        intro j hj hnzj
        by_cases hjk : j = k
        · subst hjk; exact Nat.le_refl _
        · exact absurd (findMinRow_none hpv j (by omega)) hnzj
      | some j₁ =>
        rw [hpv] at h
        rcases ih hpv with ⟨hj1, hnz1, hmin1⟩
        by_cases hlt : valP p (M i k) < valP p (M i j₁)
        · simp only [hlt, ↓reduceIte] at h; cases h
          refine ⟨Nat.lt_succ_self k, hnz_k, ?_⟩
          intro j hj hnzj
          by_cases hjk : j = k
          · subst hjk; exact Nat.le_refl _
          · have := hmin1 j (by omega) hnzj; omega
        · simp only [hlt, ↓reduceIte] at h; cases h
          refine ⟨Nat.lt_succ_of_lt hj1, hnz1, ?_⟩
          intro j hj hnzj
          by_cases hjk : j = k
          · subst hjk; omega
          · exact hmin1 j (by omega) hnzj

private def findMinMat (p : Nat) (M : MatQ) (r : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | m + 1 =>
    let prev := findMinMat p M r m
    match zn p M m r with
    | none => prev
    | some j =>
      match prev with
      | none => some (m, j)
      | some (i', j') => if valP p (M m j) < valP p (M i' j') then some (m, j) else some (i', j')

private lemma findMinMat_none {p : Nat} {M : MatQ} {m r : Nat}
    (h : findMinMat p M r m = none) : ∀ i j, i < m → j < r → ratEq (M i j) 0 := by
  induction m with
  | zero => intro i _ hi; omega
  | succ k ih =>
    unfold findMinMat at h
    cases hr : zn p M k r with
    | none =>
      rw [hr] at h
      intro i j hi hj
      by_cases hik : i = k
      · subst hik; exact findMinRow_none hr j hj
      · exact ih h i j (by omega) hj
    | some j₀ =>
      rw [hr] at h
      cases hpv : findMinMat p M r k with
      | none => rw [hpv] at h; cases h
      | some p' =>
        rw [hpv] at h
        by_cases hlt : valP p (M k j₀) < valP p (M p'.1 p'.2)
        · simp [hlt] at h
        · simp [hlt] at h

private lemma findMinMat_some {p : Nat} {M : MatQ} {m r i₀ j₀ : Nat}
    (h : findMinMat p M r m = some (i₀, j₀)) :
    i₀ < m ∧ j₀ < r ∧ ¬ ratEq (M i₀ j₀) 0 ∧
    ∀ i j, i < m → j < r → ¬ ratEq (M i j) 0 → valP p (M i₀ j₀) ≤ valP p (M i j) := by
  induction m generalizing i₀ j₀ with
  | zero => unfold findMinMat at h; cases h
  | succ k ih =>
    unfold findMinMat at h
    cases hr : zn p M k r with
    | none =>
      rw [hr] at h
      rcases ih h with ⟨hi0, hj0, hnz, hmin⟩
      refine ⟨Nat.lt_succ_of_lt hi0, hj0, hnz, ?_⟩
      intro i j hi hj hnzij
      by_cases hik : i = k
      · subst hik; exact absurd (findMinRow_none hr j hj) hnzij
      · exact hmin i j (by omega) hj hnzij
    | some j₁ =>
      rw [hr] at h
      rcases findMinRow_some hr with ⟨hj1, hnz1, hmin1⟩
      cases hpv : findMinMat p M r k with
      | none =>
        rw [hpv] at h; cases h
        refine ⟨Nat.lt_succ_self k, hj1, hnz1, ?_⟩
        intro i j hi hj hnzij
        by_cases hik : i = k
        · subst hik; exact hmin1 j hj hnzij
        · exact absurd (findMinMat_none hpv i j (by omega) hj) hnzij
      | some pair =>
        rcases pair with ⟨i', j'⟩
        rw [hpv] at h
        rcases ih hpv with ⟨hi', hj', hnz', hmin'⟩
        by_cases hlt : valP p (M k j₁) < valP p (M i' j')
        · simp only [hlt, ↓reduceIte] at h; cases h
          refine ⟨Nat.lt_succ_self k, hj1, hnz1, ?_⟩
          intro i j hi hj hnzij
          by_cases hik : i = k
          · subst hik; exact hmin1 j hj hnzij
          · have := hmin' i j (by omega) hj hnzij; omega
        · simp only [hlt, ↓reduceIte] at h; cases h
          refine ⟨Nat.lt_succ_of_lt hi', hj', hnz', ?_⟩
          intro i j hi hj hnzij
          by_cases hik : i = k
          · subst hik; have := hmin1 j hj hnzij; omega
          · exact hmin' i j (by omega) hj hnzij

-- Elementary Z_(p)-invertible matrices

private def zH (a b : Nat) : MatQ :=
  fun i j => if i == swapIdx a b j then 1 else 0

private lemma isLocIntMat_elemSwap {p m a b : Nat} (hp : IsPrimeNat p) :
    IsLocIntMat p m m (zH a b) := by
  intro i j _ _
  unfold zH
  by_cases h : (i == swapIdx a b j) = true
  · simp [h, isLocInt_one hp]
  · simp [h, zU hp]

private lemma mul_elemSwap_left {m r a b : Nat} (ha : a < m) (hb : b < m) (M : MatQ) :
    MatEqQ m r (matMulQ m (zH a b) M) (fun i j => M (swapIdx a b i) j) := by
  intro i j hi _
  simp only [matMulQ, zH]
  have hsw_lt : swapIdx a b i < m := swapIdx_lt ha hb hi
  have h1 := qX hsw_lt (fun t => (if i == swapIdx a b t then (1 : RatQ) else 0) * M t j) (by
    intro t _ ht
    have hne : i ≠ swapIdx a b t := by
      intro heq
      have h2 := congrArg (swapIdx a b) heq
      rw [zD] at h2
      exact ht h2.symm
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact qL _)
  rw [zD] at h1
  simp only [beq_self_eq_true, ↓reduceIte] at h1
  exact qA h1 (qw _)

private lemma mul_elemSwap_right {m r a b : Nat} (ha : a < r) (hb : b < r) (M : MatQ) :
    MatEqQ m r (matMulQ r M (zH a b)) (fun i j => M i (swapIdx a b j)) := by
  intro i j _ hj
  simp only [matMulQ, zH]
  have hsw_lt : swapIdx a b j < r := swapIdx_lt ha hb hj
  have h1 := qX hsw_lt (fun t => M i t * (if t == swapIdx a b j then (1 : RatQ) else 0)) (by
    intro t _ ht
    simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte]
    exact qI _)
  simp only [beq_self_eq_true, ↓reduceIte] at h1
  exact qA h1 (qc _)

private lemma isInvMatLoc_elemSwap {p m a b : Nat} (hp : IsPrimeNat p) (ha : a < m) (hb : b < m) :
    IsInvMatLoc p m (zH a b) := by
  refine ⟨isLocIntMat_elemSwap hp, zH a b, isLocIntMat_elemSwap hp, ?_, ?_⟩
  · refine qG (mul_elemSwap_left ha hb (zH a b)) ?_
    intro i j _ _
    unfold zH matIdQ
    by_cases h : i = j
    · subst h; simp [qB]
    · have hne : swapIdx a b i ≠ swapIdx a b j := by
        intro heq
        have h2 := congrArg (swapIdx a b) heq
        rw [zD, zD] at h2
        exact h h2
      simp [beq_false_of_ne h, beq_false_of_ne hne, qB]
  · refine qG (mul_elemSwap_left ha hb (zH a b)) ?_
    intro i j _ _
    unfold zH matIdQ
    by_cases h : i = j
    · subst h; simp [qB]
    · have hne : swapIdx a b i ≠ swapIdx a b j := by
        intro heq
        have h2 := congrArg (swapIdx a b) heq
        rw [zD, zD] at h2
        exact h h2
      simp [beq_false_of_ne h, beq_false_of_ne hne, qB]

private def zI (u : RatQ) : MatQ :=
  fun i j => if i == j then (if i == 0 then u else 1) else 0

private lemma isLocIntMat_elemScale0 {p m : Nat} (hp : IsPrimeNat p) {u : RatQ} (hu : IsLocInt p u) :
    IsLocIntMat p m m (zI u) := by
  intro i j _ _
  unfold zI
  by_cases h1 : (i == j) = true
  · by_cases h2 : (i == 0) = true
    · simp [h1, h2, hu]
    · simp [h1, h2, isLocInt_one hp]
  · simp [h1, zU hp]

private lemma mul_elemScale0_left {m r : Nat} (u : RatQ) (M : MatQ) :
    MatEqQ m r (matMulQ m (zI u) M)
      (fun i j => if i == 0 then u * M 0 j else M i j) := by
  intro i j hi _
  simp only [matMulQ, zI]
  have h1 := qX hi
    (fun t => (if i == t then (if i == 0 then u else 1) else 0) * M t j) (by
    intro t _ ht
    simp only [beq_false_of_ne (Ne.symm ht), Bool.false_eq_true, ↓reduceIte]
    exact qL _)
  simp only [beq_self_eq_true, ↓reduceIte] at h1
  by_cases hi0 : i = 0
  · subst hi0; simpa using h1
  · have hne : (i == 0) = false := beq_false_of_ne hi0
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    exact qA h1 (qw _)

private lemma isInvMatLoc_elemScale0 {p m : Nat} (hp : IsPrimeNat p) {u uinv : RatQ}
    (hu : IsLocInt p u) (hui : IsLocInt p uinv) (hmul : ratEq (u * uinv) 1) :
    IsInvMatLoc p m (zI u) := by
  refine ⟨isLocIntMat_elemScale0 hp hu, zI uinv, isLocIntMat_elemScale0 hp hui, ?_, ?_⟩
  · refine qG (mul_elemScale0_left u (zI uinv)) ?_
    intro i j _ _
    unfold zI matIdQ
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0; simpa using hmul
      · simp [beq_false_of_ne (Ne.symm hj0), qI]
    · simp [beq_false_of_ne hi0, qB]
  · refine qG (mul_elemScale0_left uinv (zI u)) ?_
    intro i j _ _
    unfold zI matIdQ
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0; simpa using qA (qU uinv u) hmul
      · simp [beq_false_of_ne (Ne.symm hj0), qI]
    · simp [beq_false_of_ne hi0, qB]

private def zQ (v : Nat → RatQ) : MatQ :=
  fun i k => if i == k then 1 else if k == 0 then -(v i) else 0

private lemma isLocIntMat_clearCol0 {p m : Nat} (hp : IsPrimeNat p) {v : Nat → RatQ}
    (hv : ∀ i, i < m → IsLocInt p (v i)) : IsLocIntMat p m m (zQ v) := by
  intro i k hi _
  unfold zQ
  by_cases h1 : (i == k) = true
  · simp [h1, isLocInt_one hp]
  · by_cases h2 : (k == 0) = true
    · simp [h1, h2, isLocInt_neg hp (hv i hi)]
    · simp [h1, h2, zU hp]

private lemma mul_clearCol0_left {m r : Nat} (hm : 0 < m) (v : Nat → RatQ) (M : MatQ) :
    MatEqQ m r (matMulQ m (zQ v) M)
      (fun i j => if i == 0 then M 0 j else M i j - v i * M 0 j) := by
  intro i j hi _
  simp only [matMulQ, zQ]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [beq_self_eq_true, ↓reduceIte]
    have h1 := qX hm (fun t => (if 0 == t then (1 : RatQ) else if t == 0 then -(v 0) else 0) * M t j) (by
      intro t _ ht
      simp only [beq_false_of_ne (Ne.symm ht), beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte]
      exact qL _)
    simp only [beq_self_eq_true, ↓reduceIte] at h1
    exact qA h1 (qw _)
  · have hne0 : (i == 0) = false := beq_false_of_ne hi0
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    -- Split sum into t = 0 and t = i
    let f : Nat → RatQ := fun t => (if i == t then (1 : RatQ) else if t == 0 then -(v i) else 0) * M t j
    have hrep : ratEq (sumRatQ m (fun t => if t == 0 then (0 : RatQ) else f t))
        (sumRatQ m f + (0 - f 0)) := sumRatQ_replace hm f 0
    have hsingle : ratEq (sumRatQ m (fun t => if t == 0 then (0 : RatQ) else f t)) (M i j) := by
      have hs := qX hi (fun t => if t == 0 then (0 : RatQ) else f t) (by
        intro t _ hti
        by_cases ht0 : t = 0
        · subst ht0; simp [qB]
        · simp only [beq_false_of_ne ht0, Bool.false_eq_true, ↓reduceIte, f,
            beq_false_of_ne (Ne.symm hti)]
          exact qL _)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, f, beq_self_eq_true] at hs
      exact qA hs (qw _)
    have hf0 : ratEq (f 0) (-(v i * M 0 j)) := by
      simp only [f, hne0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact zg (v i) (M 0 j)
    have hsum : ratEq (sumRatQ m f) (M i j + f 0) := by
      have h1 : ratEq (sumRatQ m f + (0 - f 0)) (M i j) := qA (qF hrep) hsingle
      have h2 := qC h1 (qB (f 0))
      have h3 : ratEq ((sumRatQ m f + (0 - f 0)) + f 0) (sumRatQ m f) :=
        qA (qQ _ _ _)
          (qA (qC (qB _)
            (qA (qC (zk _) (qB _))
              (qA (qe _ _) (qi _))))
            (qJ _))
      exact qA (qF h3) h2
    exact qA hsum (qC (qB _) hf0)

private lemma isInvMatLoc_clearCol0 {p m : Nat} (hp : IsPrimeNat p) (hm : 0 < m)
    {v : Nat → RatQ} (hv : ∀ i, i < m → IsLocInt p (v i)) :
    IsInvMatLoc p m (zQ v) := by
  let vneg : Nat → RatQ := fun i => -(v i)
  have hvneg : ∀ i, i < m → IsLocInt p (vneg i) := fun i hi => isLocInt_neg hp (hv i hi)
  refine ⟨isLocIntMat_clearCol0 hp hv, zQ vneg, isLocIntMat_clearCol0 hp hvneg, ?_, ?_⟩
  · refine qG (mul_clearCol0_left hm v (zQ vneg)) ?_
    intro i j _ _
    unfold zQ matIdQ
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0; simp [qB]
      · simp [beq_false_of_ne (Ne.symm hj0), beq_false_of_ne hj0, qB]
    · simp only [beq_false_of_ne hi0, Bool.false_eq_true, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [beq_self_eq_true, beq_false_of_ne hi0, beq_false_of_ne (Ne.symm hi0),
          Bool.false_eq_true, ↓reduceIte]
        exact qA (qW (qB 1) (qI _)) (zL 1)
      · by_cases hj0 : j = 0
        · subst hj0
          simp only [beq_false_of_ne hi0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, vneg]
          refine qA (qW (ratEq_neg_neg _) (qc _)) ?_
          exact zV _
        · simp only [beq_false_of_ne hij, beq_false_of_ne hj0, beq_false_of_ne (Ne.symm hj0),
            Bool.false_eq_true, ↓reduceIte]
          exact qA (qW (qB 0) (qI _)) (zL 0)
  · refine qG (mul_clearCol0_left hm vneg (zQ v)) ?_
    intro i j _ _
    unfold zQ matIdQ
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0; simp [qB]
      · simp [beq_false_of_ne (Ne.symm hj0), beq_false_of_ne hj0, qB]
    · simp only [beq_false_of_ne hi0, Bool.false_eq_true, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [beq_self_eq_true, beq_false_of_ne hi0, beq_false_of_ne (Ne.symm hi0),
          Bool.false_eq_true, ↓reduceIte]
        exact qA (qW (qB 1) (qI _)) (zL 1)
      · by_cases hj0 : j = 0
        · subst hj0
          simp only [beq_false_of_ne hi0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, vneg]
          refine qA (qW (qB _) (qc _)) ?_
          exact zV _
        · simp only [beq_false_of_ne hij, beq_false_of_ne hj0, beq_false_of_ne (Ne.symm hj0),
            Bool.false_eq_true, ↓reduceIte]
          exact qA (qW (qB 0) (qI _)) (zL 0)

private def zP (w : Nat → RatQ) : MatQ :=
  fun k j => if k == j then 1 else if k == 0 then -(w j) else 0

private lemma isLocIntMat_clearRow0 {p r : Nat} (hp : IsPrimeNat p) {w : Nat → RatQ}
    (hw : ∀ j, j < r → IsLocInt p (w j)) : IsLocIntMat p r r (zP w) := by
  intro k j _ hj
  unfold zP
  by_cases h1 : (k == j) = true
  · simp [h1, isLocInt_one hp]
  · by_cases h2 : (k == 0) = true
    · simp [h1, h2, isLocInt_neg hp (hw j hj)]
    · simp [h1, h2, zU hp]

private lemma mul_clearRow0_right {m r : Nat} (hr : 0 < r) (w : Nat → RatQ) (M : MatQ) :
    MatEqQ m r (matMulQ r M (zP w))
      (fun i j => if j == 0 then M i 0 else M i j - M i 0 * w j) := by
  intro i j _ hj
  simp only [matMulQ, zP]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [beq_self_eq_true, ↓reduceIte]
    have h1 := qX hr (fun t => M i t * (if t == 0 then (1 : RatQ) else if t == 0 then -(w 0) else 0)) (by
      intro t _ ht
      simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte]
      exact qI _)
    simp only [beq_self_eq_true, ↓reduceIte] at h1
    exact qA h1 (qc _)
  · have hne0 : (j == 0) = false := beq_false_of_ne hj0
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    let f : Nat → RatQ := fun t => M i t * (if t == j then (1 : RatQ) else if t == 0 then -(w j) else 0)
    have hrep : ratEq (sumRatQ r (fun t => if t == 0 then (0 : RatQ) else f t))
        (sumRatQ r f + (0 - f 0)) := sumRatQ_replace hr f 0
    have hsingle : ratEq (sumRatQ r (fun t => if t == 0 then (0 : RatQ) else f t)) (M i j) := by
      have hs := qX hj (fun t => if t == 0 then (0 : RatQ) else f t) (by
        intro t _ htj
        by_cases ht0 : t = 0
        · subst ht0; simp [qB]
        · simp only [beq_false_of_ne ht0, Bool.false_eq_true, ↓reduceIte, f,
            beq_false_of_ne htj]
          exact qI _)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, f, beq_self_eq_true] at hs
      exact qA hs (qc _)
    have hf0 : ratEq (f 0) (-(M i 0 * w j)) := by
      simp only [f, beq_false_of_ne (Ne.symm hj0), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact ratEq_mul_neg (M i 0) (w j)
    have hsum : ratEq (sumRatQ r f) (M i j + f 0) := by
      have h1 : ratEq (sumRatQ r f + (0 - f 0)) (M i j) := qA (qF hrep) hsingle
      have h2 := qC h1 (qB (f 0))
      have h3 : ratEq ((sumRatQ r f + (0 - f 0)) + f 0) (sumRatQ r f) :=
        qA (qQ _ _ _)
          (qA (qC (qB _)
            (qA (qC (zk _) (qB _))
              (qA (qe _ _) (qi _))))
            (qJ _))
      exact qA (qF h3) h2
    exact qA hsum (qC (qB _) hf0)

private lemma isInvMatLoc_clearRow0 {p r : Nat} (hp : IsPrimeNat p) (hr : 0 < r)
    {w : Nat → RatQ} (hw : ∀ j, j < r → IsLocInt p (w j)) :
    IsInvMatLoc p r (zP w) := by
  let wneg : Nat → RatQ := fun j => -(w j)
  have hwneg : ∀ j, j < r → IsLocInt p (wneg j) := fun j hj => isLocInt_neg hp (hw j hj)
  refine ⟨isLocIntMat_clearRow0 hp hw, zP wneg, isLocIntMat_clearRow0 hp hwneg, ?_, ?_⟩
  · refine qG (mul_clearRow0_right hr wneg (zP w)) ?_
    intro i j _ _
    unfold zP matIdQ
    by_cases hj0 : j = 0
    · subst hj0
      by_cases hi0 : i = 0
      · subst hi0; simp [qB]
      · simp [beq_false_of_ne hi0, qB]
    · simp only [beq_false_of_ne hj0, Bool.false_eq_true, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [beq_self_eq_true, beq_false_of_ne hj0, Bool.false_eq_true, ↓reduceIte]
        exact qA (qW (qB 1) (qL _)) (zL 1)
      · by_cases hi0 : i = 0
        · subst hi0
          simp only [beq_false_of_ne (Ne.symm hj0), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, wneg]
          refine qA (qW (qB _) (qw _)) ?_
          exact zV _
        · simp only [beq_false_of_ne hij, beq_false_of_ne hi0, Bool.false_eq_true, ↓reduceIte]
          exact qA (qW (qB 0) (qL _)) (zL 0)
  · refine qG (mul_clearRow0_right hr w (zP wneg)) ?_
    intro i j _ _
    unfold zP matIdQ
    by_cases hj0 : j = 0
    · subst hj0
      by_cases hi0 : i = 0
      · subst hi0; simp [qB]
      · simp [beq_false_of_ne hi0, qB]
    · simp only [beq_false_of_ne hj0, Bool.false_eq_true, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [beq_self_eq_true, beq_false_of_ne hj0, Bool.false_eq_true, ↓reduceIte]
        exact qA (qW (qB 1) (qL _)) (zL 1)
      · by_cases hi0 : i = 0
        · subst hi0
          simp only [beq_false_of_ne (Ne.symm hj0), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, wneg]
          refine qA (qW (ratEq_neg_neg _) (qw _)) ?_
          exact zV _
        · simp only [beq_false_of_ne hij, beq_false_of_ne hi0, Bool.false_eq_true, ↓reduceIte]
          exact qA (qW (qB 0) (qL _)) (zL 0)

private def qK (A : MatQ) : MatQ :=
  fun i j => if i == 0 then (if j == 0 then 1 else 0) else if j == 0 then 0 else A (i - 1) (j - 1)

private lemma isLocIntMat_blockDiag1 {p m r : Nat} (hp : IsPrimeNat p) {A : MatQ}
    (hA : IsLocIntMat p m r A) : IsLocIntMat p (m + 1) (r + 1) (qK A) := by
  intro i j hi hj
  unfold qK
  cases i with
  | zero =>
    cases j with
    | zero => simp [isLocInt_one hp]
    | succ j' => simp [zU hp]
  | succ i' =>
    cases j with
    | zero => simp [zU hp]
    | succ j' =>
      simp only [beq_false_of_ne (Nat.succ_ne_zero _), Bool.false_eq_true, ↓reduceIte,
        Nat.add_sub_cancel]
      exact hA i' j' (by omega) (by omega)

private lemma sumRatQ_shift (k : Nat) (f : Nat → RatQ) :
    ratEq (sumRatQ (k + 1) f) (f 0 + sumRatQ k (fun t => f (t + 1))) := by
  induction k with
  | zero =>
    simp only [sumRatQ]
    exact qA (qY _) (qF (qJ _))
  | succ n ih =>
    simp only [sumRatQ]
    exact qA (qC ih (qB _)) (qQ _ _ _)

private lemma matMulQ_blockDiag1 {m k r : Nat} (A B : MatQ) :
    MatEqQ (m + 1) (r + 1) (matMulQ (k + 1) (qK A) (qK B))
      (qK (matMulQ k A B)) := by
  intro i j _ _
  simp only [matMulQ]
  refine qA (sumRatQ_shift k _) ?_
  cases i with
  | zero =>
    cases j with
    | zero =>
      have hz : ratEq (sumRatQ k (fun t => qK A 0 (t + 1) * qK B (t + 1) 0)) 0 := by
        refine qA (qD (g := fun _ => 0) (fun t _ => ?_)) (qa k)
        unfold qK
        simp only [beq_self_eq_true, beq_false_of_ne (Nat.succ_ne_zero t), Bool.false_eq_true, ↓reduceIte]
        exact qL 0
      unfold qK
      simp only [beq_self_eq_true, ↓reduceIte]
      exact qA (qC (qw 1) hz) (qJ 1)
    | succ j' =>
      have hz : ratEq (sumRatQ k (fun t => qK A 0 (t + 1) * qK B (t + 1) (j' + 1))) 0 := by
        refine qA (qD (g := fun _ => 0) (fun t _ => ?_)) (qa k)
        unfold qK
        simp only [beq_self_eq_true, beq_false_of_ne (Nat.succ_ne_zero t), Bool.false_eq_true, ↓reduceIte]
        exact qL _
      unfold qK
      simp only [beq_self_eq_true, beq_false_of_ne (Nat.succ_ne_zero j'), Bool.false_eq_true, ↓reduceIte]
      exact qA (qC (qw 0) hz) (qJ 0)
  | succ i' =>
    cases j with
    | zero =>
      have hz : ratEq (sumRatQ k (fun t => qK A (i' + 1) (t + 1) * qK B (t + 1) 0)) 0 := by
        refine qA (qD (g := fun _ => 0) (fun t _ => ?_)) (qa k)
        unfold qK
        simp only [beq_self_eq_true, beq_false_of_ne (Nat.succ_ne_zero t), Bool.false_eq_true, ↓reduceIte]
        exact qI _
      unfold qK
      simp only [beq_self_eq_true, beq_false_of_ne (Nat.succ_ne_zero i'), Bool.false_eq_true, ↓reduceIte]
      exact qA (qC (qL 1) hz) (qJ 0)
    | succ j' =>
      have h0 : ratEq (qK A (i' + 1) 0 * qK B 0 (j' + 1)) 0 := by
        unfold qK
        simp only [beq_self_eq_true, beq_false_of_ne (Nat.succ_ne_zero i'), Bool.false_eq_true, ↓reduceIte]
        exact qL _
      refine qA (qC h0 (qD (g := fun t => A i' t * B t j') ?_)) ?_
      · intro t _
        unfold qK
        simp only [beq_false_of_ne (Nat.succ_ne_zero _), Bool.false_eq_true, ↓reduceIte,
          Nat.add_sub_cancel]
        exact qB _
      · unfold qK
        simp only [beq_false_of_ne (Nat.succ_ne_zero _), Bool.false_eq_true, ↓reduceIte,
          Nat.add_sub_cancel]
        exact qY _

private lemma isInvMatLoc_blockDiag1 {p m : Nat} (hp : IsPrimeNat p) {A : MatQ}
    (hA : IsInvMatLoc p m A) : IsInvMatLoc p (m + 1) (qK A) := by
  rcases hA with ⟨hAl, Ainv, hAil, h1, h2⟩
  refine ⟨isLocIntMat_blockDiag1 hp hAl, qK Ainv, isLocIntMat_blockDiag1 hp hAil, ?_, ?_⟩
  · refine qG (matMulQ_blockDiag1 A Ainv) ?_
    intro i j hi hj
    unfold qK matIdQ
    cases i with
    | zero =>
      cases j with
      | zero => simp [qB]
      | succ j' => simp [beq_false_of_ne (Nat.succ_ne_zero j'), beq_false_of_ne (Ne.symm (Nat.succ_ne_zero j')), qB]
    | succ i' =>
      cases j with
      | zero => simp [beq_false_of_ne (Nat.succ_ne_zero i'), qB]
      | succ j' =>
        simp only [beq_false_of_ne (Nat.succ_ne_zero _), Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
        have h := h1 i' j' (by omega) (by omega)
        unfold matIdQ at h
        by_cases hij : i' = j'
        · subst hij; simpa using h
        · simp only [beq_false_of_ne hij, beq_false_of_ne (by omega : i' + 1 ≠ j' + 1),
            Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact h
  · refine qG (matMulQ_blockDiag1 Ainv A) ?_
    intro i j hi hj
    unfold qK matIdQ
    cases i with
    | zero =>
      cases j with
      | zero => simp [qB]
      | succ j' => simp [beq_false_of_ne (Nat.succ_ne_zero j'), beq_false_of_ne (Ne.symm (Nat.succ_ne_zero j')), qB]
    | succ i' =>
      cases j with
      | zero => simp [beq_false_of_ne (Nat.succ_ne_zero i'), qB]
      | succ j' =>
        simp only [beq_false_of_ne (Nat.succ_ne_zero _), Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
        have h := h2 i' j' (by omega) (by omega)
        unfold matIdQ at h
        by_cases hij : i' = j'
        · subst hij; simpa using h
        · simp only [beq_false_of_ne hij, beq_false_of_ne (by omega : i' + 1 ≠ j' + 1),
            Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact h

-- Constructive Smith Normal Form over Z_(p)

private lemma hasSNF_exists {p : Nat} (hp : IsPrimeNat p) :
    ∀ (m r : Nat) (M : MatQ), IsLocIntMat p m r M →
      ∃ (ρ : Nat) (exps : Nat → Nat), HasSNF p m r M ρ exps := by
  intro m
  induction m with
  | zero =>
    intro r M _
    refine ⟨0, fun _ => 0, Nat.zero_le 0, Nat.zero_le r, fun _ _ _ hj => by omega,
      matIdQ, matIdQ, isInvMatLoc_id hp, isInvMatLoc_id hp, ?_⟩
    intro i _ hi; omega
  | succ m' ih =>
    intro r M hM
    cases hfind : findMinMat p M r (m' + 1) with
    | none =>
      have hzero := findMinMat_none hfind
      refine ⟨0, fun _ => 0, Nat.zero_le _, Nat.zero_le r, fun _ _ _ hj => by omega,
        matIdQ, matIdQ, isInvMatLoc_id hp, isInvMatLoc_id hp, ?_⟩
      refine qG (matEqQ_mul_id (m' + 1) r _) (qG (qj (m' + 1) r M) ?_)
      intro i j hi hj
      have hz0 : diagPowQ p 0 (fun _ => 0) i j = 0 := by unfold diagPowQ; simp
      rw [hz0]
      exact hzero i j hi hj
    | some pair =>
      rcases pair with ⟨i₀, j₀⟩
      rcases findMinMat_some hfind with ⟨hi₀, hj₀, hnz₀, hmin₀⟩
      cases r with
      | zero => omega
      | succ r' =>
        let e₀ := valP p (M i₀ j₀)
        have hdivM : ∀ i j, i < m' + 1 → j < r' + 1 → zK p e₀ (M i j) := by
          intro i j hi hj
          by_cases hz : ratEq (M i j) 0
          · exact divByPowP_of_ratEq hp (qF hz) (divByPowP_zero hp)
          · exact divByPowP_of_ge_valP hp (hM i j hi hj) hz (hmin₀ i j hi hj hz)
        rcases valP_factorization hp (hM i₀ j₀ hi₀ hj₀) hnz₀ with ⟨u, hu, huinv, hu_mul, hfac⟩
        -- Step 1: swap (i0, j0) to (0, 0) and scale row 0 by u^-1
        let U₁ := matMulQ (m' + 1) (zI (ratInv u)) (zH 0 i₀)
        let V₁ := zH 0 j₀
        have hU₁ : IsInvMatLoc p (m' + 1) U₁ :=
          isInvMatLoc_mul hp (isInvMatLoc_elemScale0 hp huinv hu
            (qA (qU _ _) hu_mul)) (isInvMatLoc_elemSwap hp (Nat.succ_pos m') hi₀)
        have hV₁ : IsInvMatLoc p (r' + 1) V₁ :=
          isInvMatLoc_elemSwap hp (Nat.succ_pos r') hj₀
        let M₁ := matMulQ (r' + 1) (matMulQ (m' + 1) U₁ M) V₁
        have hM₁_entry : ∀ i j, i < m' + 1 → j < r' + 1 →
            ratEq (M₁ i j) (if i == 0 then ratInv u * M (swapIdx 0 i₀ 0) (swapIdx 0 j₀ j)
              else M (swapIdx 0 i₀ i) (swapIdx 0 j₀ j)) := by
          intro i j hi hj
          have h1 : MatEqQ (m' + 1) (r' + 1) (matMulQ (m' + 1) U₁ M)
              (fun i' j' => if i' == 0 then ratInv u * M (swapIdx 0 i₀ 0) j' else M (swapIdx 0 i₀ i') j') := by
            refine qG (qO (zI (ratInv u)) (zH 0 i₀) M) ?_
            refine qG (qH (qR _ _ _) (mul_elemSwap_left (Nat.succ_pos m') hi₀ M)) ?_
            exact mul_elemScale0_left (ratInv u) _
          have h2 : MatEqQ (m' + 1) (r' + 1) M₁
              (fun i' j' => if i' == 0 then ratInv u * M (swapIdx 0 i₀ 0) (swapIdx 0 j₀ j')
                else M (swapIdx 0 i₀ i') (swapIdx 0 j₀ j')) := by
            refine qG (qH h1 (qR _ _ _)) ?_
            exact mul_elemSwap_right (Nat.succ_pos r') hj₀ _
          exact h2 i j hi hj
        have hsw0_i : swapIdx 0 i₀ 0 = i₀ := by unfold swapIdx; simp
        have hsw0_j : swapIdx 0 j₀ 0 = j₀ := by unfold swapIdx; simp
        have hM₁_00 : ratEq (M₁ 0 0) (powP p e₀) := by
          have h := hM₁_entry 0 0 (Nat.succ_pos m') (Nat.succ_pos r')
          simp only [beq_self_eq_true, ↓reduceIte, hsw0_i, hsw0_j] at h
          refine qA h ?_
          refine qA (qE (qB _) hfac) ?_
          refine qA (qF (qM _ _ _)) ?_
          refine qA (qE (qU _ _) (qB _)) ?_
          refine qA (qM _ _ _) ?_
          refine qA (qE (qB _) (qA (qU _ _) hu_mul)) ?_
          exact qc _
        have hdivM₁ : ∀ i j, i < m' + 1 → j < r' + 1 → zK p e₀ (M₁ i j) := by
          intro i j hi hj
          have he := hM₁_entry i j hi hj
          apply divByPowP_of_ratEq hp (qF he)
          by_cases hi0 : i = 0
          · subst hi0
            simp only [beq_self_eq_true, ↓reduceIte]
            exact divByPowP_mul_left hp huinv (hdivM _ _ (swapIdx_lt (Nat.succ_pos m') hi₀ (Nat.succ_pos m'))
              (swapIdx_lt (Nat.succ_pos r') hj₀ hj))
          · simp only [beq_false_of_ne hi0, Bool.false_eq_true, ↓reduceIte]
            exact hdivM _ _ (swapIdx_lt (Nat.succ_pos m') hi₀ hi) (swapIdx_lt (Nat.succ_pos r') hj₀ hj)
        -- Step 2: clear column 0 and row 0 using one-shot clearCol0Mat and clearRow0Mat
        let v : Nat → RatQ := fun i => M₁ i 0 * powPInv p e₀
        let w : Nat → RatQ := fun j => M₁ 0 j * powPInv p e₀
        have hv : ∀ i, i < m' + 1 → IsLocInt p (v i) := fun i hi => hdivM₁ i 0 hi (Nat.succ_pos r')
        have hw : ∀ j, j < r' + 1 → IsLocInt p (w j) := fun j hj => hdivM₁ 0 j (Nat.succ_pos m') hj
        let L := zQ v
        let R := zP w
        have hL : IsInvMatLoc p (m' + 1) L := isInvMatLoc_clearCol0 hp (Nat.succ_pos m') hv
        have hR : IsInvMatLoc p (r' + 1) R := isInvMatLoc_clearRow0 hp (Nat.succ_pos r') hw
        let M₂ := matMulQ (r' + 1) (matMulQ (m' + 1) L M₁) R
        have hLM₁ := mul_clearCol0_left (r := r' + 1) (Nat.succ_pos m') v M₁
        have hM₂_eq : MatEqQ (m' + 1) (r' + 1) M₂
            (fun i j =>
              if i == 0 then (if j == 0 then powP p e₀ else 0)
              else if j == 0 then 0
              else M₁ i j - v i * M₁ 0 j) := by
          refine qG (qH hLM₁ (qR _ _ R)) ?_
          refine qG (mul_clearRow0_right (Nat.succ_pos r') w _) ?_
          intro i j hi hj
          by_cases hi0 : i = 0
          · subst hi0
            by_cases hj0 : j = 0
            · subst hj0; simpa using hM₁_00
            · simp only [beq_self_eq_true, beq_false_of_ne hj0, Bool.false_eq_true, ↓reduceIte]
              have hmul : ratEq (M₁ 0 0 * w j) (M₁ 0 j) := by
                refine qA (qE hM₁_00 (qB _)) ?_
                refine qA (qF (qM _ _ _)) ?_
                refine qA (qE (qU _ _) (qB _)) ?_
                refine qA (qM _ _ _) ?_
                exact qA (qE (qB _) (powP_mul_inv hp e₀)) (qc _)
              exact qA (qW (qB _) hmul) (zV _)
          · simp only [beq_false_of_ne hi0, Bool.false_eq_true, ↓reduceIte]
            have hcol0 : ratEq (M₁ i 0 - v i * M₁ 0 0) 0 := by
              have hmul : ratEq (v i * M₁ 0 0) (M₁ i 0) := by
                refine qA (qE (qB _) hM₁_00) ?_
                refine qA (qM _ _ _) ?_
                exact qA (qE (qB _)
                  (qA (qU _ _) (powP_mul_inv hp e₀))) (qc _)
              exact qA (qW (qB _) hmul) (zV _)
            by_cases hj0 : j = 0
            · subst hj0; simpa using hcol0
            · simp only [beq_false_of_ne hj0, Bool.false_eq_true, ↓reduceIte]
              exact qA (qW (qB _)
                (qA (qE hcol0 (qB _)) (qL _))) (zL _)
        -- Step 3: divide bottom-right m' x r' submatrix by p^{e0} and recurse!
        let N : MatQ := fun i j => (M₁ (i + 1) (j + 1) - v (i + 1) * M₁ 0 (j + 1)) * powPInv p e₀
        have hN : IsLocIntMat p m' r' N := by
          intro i j hi hj
          exact divByPowP_sub hp (hdivM₁ (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj))
            (divByPowP_mul_left hp (hv (i + 1) (Nat.succ_lt_succ hi))
              (hdivM₁ 0 (j + 1) (Nat.succ_pos m') (Nat.succ_lt_succ hj)))
        rcases ih r' N hN with ⟨ρ', exps', hρ'm, hρ'r, hmono', U', V', hU', hV', hSNF'⟩
        let exps : Nat → Nat := fun k => if k == 0 then e₀ else e₀ + exps' (k - 1)
        let Ufinal := matMulQ (m' + 1) (qK U') (matMulQ (m' + 1) L U₁)
        let Vfinal := matMulQ (r' + 1) (matMulQ (r' + 1) V₁ R) (qK V')
        refine ⟨ρ' + 1, exps, Nat.succ_le_succ hρ'm, Nat.succ_le_succ hρ'r, ?_,
          Ufinal, Vfinal,
          isInvMatLoc_mul hp (isInvMatLoc_blockDiag1 hp hU') (isInvMatLoc_mul hp hL hU₁),
          isInvMatLoc_mul hp (isInvMatLoc_mul hp hV₁ hR) (isInvMatLoc_blockDiag1 hp hV'), ?_⟩
        · intro i j hij hj
          unfold exps
          cases i with
          | zero =>
            cases j with
            | zero => simp
            | succ j' => simp
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [beq_false_of_ne (Nat.succ_ne_zero _), Bool.false_eq_true, ↓reduceIte,
                Nat.add_sub_cancel]
              have := hmono' i' j' (by omega) (by omega)
              omega
        · -- Show Ufinal * M * Vfinal = diagPowQ p (ρ' + 1) exps
          have hreassoc : MatEqQ (m' + 1) (r' + 1)
              (matMulQ (r' + 1) (matMulQ (m' + 1) Ufinal M) Vfinal)
              (matMulQ (r' + 1) (matMulQ (m' + 1) (qK U') M₂) (qK V')) := by
            have hleft : MatEqQ (m' + 1) (r' + 1) (matMulQ (m' + 1) Ufinal M)
                (matMulQ (m' + 1) (qK U') (matMulQ (m' + 1) L (matMulQ (m' + 1) U₁ M))) := by
              refine qG (qO (qK U') (matMulQ (m' + 1) L U₁) M) ?_
              exact qH (qR _ _ _) (qO L U₁ M)
            refine qG (qH hleft (qR _ _ Vfinal)) ?_
            refine qG (qO (qK U') (matMulQ (m' + 1) L (matMulQ (m' + 1) U₁ M)) Vfinal) ?_
            refine qG (qH (qR _ _ _)
              (qG (qp (qO _ (matMulQ (r' + 1) V₁ R) (qK V')))
                (qH
                  (qG (qp (qO _ V₁ R))
                    (qH (qO L (matMulQ (m' + 1) U₁ M) V₁) (qR _ _ R)))
                  (qR _ _ _)))) ?_
            exact qp (qO (qK U') M₂ (qK V'))
          refine qG hreassoc ?_
          -- Notice M2 = powP p e0 * blockDiag1Mat N!
          let M₂' : MatQ := fun i j => powP p e₀ * qK N i j
          have hM₂_scaled : MatEqQ (m' + 1) (r' + 1) M₂ M₂' := by
            refine qG hM₂_eq ?_
            intro i j _ _
            unfold M₂' qK
            cases i with
            | zero =>
              cases j with
              | zero => exact qF (qc _)
              | succ j' => exact qF (qI _)
            | succ i' =>
              cases j with
              | zero => exact qF (qI _)
              | succ j' =>
                simp only [beq_false_of_ne (Nat.succ_ne_zero _), Bool.false_eq_true, ↓reduceIte,
                  Nat.add_sub_cancel, N]
                refine qF (qA (qF (qM _ _ _)) ?_)
                refine qA (qE (qU _ _) (qB _)) ?_
                refine qA (qM _ _ _) ?_
                exact qA (qE (qB _) (powP_mul_inv hp e₀)) (qc _)
          refine qG (qH (qH (qR _ _ _) hM₂_scaled) (qR _ _ _)) ?_
          -- Pull scalar powP p e0 out of blockDiag1Mat U' * (powP p e0 * blockDiag1Mat N) * blockDiag1Mat V'
          have hpull1 : MatEqQ (m' + 1) (r' + 1)
              (matMulQ (m' + 1) (qK U') M₂')
              (fun i j => powP p e₀ * matMulQ (m' + 1) (qK U') (qK N) i j) := by
            intro i j _ _
            simp only [matMulQ, M₂']
            refine qA (qD (fun t _ =>
              qA (qF (qM _ _ _))
                (qA (qE (qU _ _) (qB _))
                  (qM _ _ _)))) ?_
            exact qF (qn (m' + 1) (powP p e₀) _)
          refine qG (qH hpull1 (qR _ _ _)) ?_
          have hpull2 : MatEqQ (m' + 1) (r' + 1)
              (matMulQ (r' + 1) (fun i j => powP p e₀ * matMulQ (m' + 1) (qK U') (qK N) i j)
                (qK V'))
              (fun i j => powP p e₀ * matMulQ (r' + 1) (matMulQ (m' + 1) (qK U') (qK N))
                (qK V') i j) := by
            intro i j _ _
            simp only [matMulQ]
            refine qA (qD (fun t _ => qM _ _ _)) ?_
            exact qF (qn (r' + 1) (powP p e₀) _)
          refine qG hpull2 ?_
          have hblock : MatEqQ (m' + 1) (r' + 1)
              (matMulQ (r' + 1) (matMulQ (m' + 1) (qK U') (qK N)) (qK V'))
              (qK (matMulQ r' (matMulQ m' U' N) V')) :=
            qG (qH (matMulQ_blockDiag1 U' N) (qR _ _ _))
              (matMulQ_blockDiag1 (matMulQ m' U' N) V')
          intro i j hi hj
          refine qA (qE (qB _) (hblock i j hi hj)) ?_
          unfold qK diagPowQ exps
          cases i with
          | zero =>
            cases j with
            | zero =>
              simp only [beq_self_eq_true, Bool.true_and, Nat.succ_pos, decide_true, ↓reduceIte]
              exact qc _
            | succ j' =>
              simp only [beq_self_eq_true, beq_false_of_ne (Nat.succ_ne_zero j'),
                beq_false_of_ne (Ne.symm (Nat.succ_ne_zero j')), Bool.false_and,
                Bool.false_eq_true, ↓reduceIte]
              exact qI _
          | succ i' =>
            cases j with
            | zero =>
              simp only [beq_self_eq_true, beq_false_of_ne (Nat.succ_ne_zero i'),
                Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact qI _
            | succ j' =>
              simp only [beq_false_of_ne (Nat.succ_ne_zero _), Bool.false_eq_true, ↓reduceIte,
                Nat.add_sub_cancel]
              refine qA (qE (qB _) (hSNF' i' j' (by omega) (by omega))) ?_
              unfold diagPowQ
              by_cases hij : i' = j'
              · subst hij
                by_cases hlt : i' < ρ'
                · have hlt' : i' + 1 < ρ' + 1 := Nat.succ_lt_succ hlt
                  simp only [beq_self_eq_true, Bool.true_and, hlt, hlt', decide_true, ↓reduceIte]
                  exact qF (powP_add e₀ (exps' i'))
                · have hlt' : ¬ (i' + 1 < ρ' + 1) := by omega
                  simp only [beq_self_eq_true, Bool.true_and, hlt, hlt', decide_false,
                    Bool.false_eq_true, ↓reduceIte]
                  exact qI _
              · simp only [beq_false_of_ne hij, beq_false_of_ne (by omega : i' + 1 ≠ j' + 1),
                  Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                exact qI _

-- Consequences of HasSNF: MatRankQ and MatRankFp

private lemma countPos_le (ρ : Nat) (exps : Nat → Nat) : countPos ρ exps ≤ ρ := by
  induction ρ with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold countPos
    by_cases h : exps k ≥ 1
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega

private lemma countPos_mono_cutoff {ρ : Nat} {exps : Nat → Nat}
    (hmono : ∀ i j, i ≤ j → j < ρ → exps i ≤ exps j) :
    (∀ i, i < ρ - countPos ρ exps → exps i = 0) ∧
    (∀ i, ρ - countPos ρ exps ≤ i → i < ρ → 1 ≤ exps i) := by
  induction ρ with
  | zero => exact ⟨fun _ hi => by omega, fun _ _ hi => by omega⟩
  | succ k ih =>
    have hmono' : ∀ i j, i ≤ j → j < k → exps i ≤ exps j :=
      fun i j hij hj => hmono i j hij (Nat.lt_succ_of_lt hj)
    rcases ih hmono' with ⟨h0, h1⟩
    have hcle := countPos_le k exps
    unfold countPos
    by_cases hk : exps k ≥ 1
    · simp only [hk, ↓reduceIte]
      have hsub : k + 1 - (countPos k exps + 1) = k - countPos k exps := by omega
      rw [hsub]
      refine ⟨h0, ?_⟩
      intro i hi1 hi2
      by_cases hik : i = k
      · subst hik; exact hk
      · exact h1 i hi1 (by omega)
    · simp only [hk, ↓reduceIte, Nat.add_zero]
      have hk0 : exps k = 0 := by omega
      have hall0 : ∀ i, i < k → exps i = 0 := by
        intro i hi
        have := hmono i k (Nat.le_of_lt hi) (Nat.lt_succ_self k)
        omega
      have hc0 : countPos k exps = 0 := by
        by_cases hne : countPos k exps = 0
        · exact hne
        · have hlt : k - countPos k exps < k := by omega
          have hge1 := h1 (k - countPos k exps) (Nat.le_refl _) hlt
          have heq0 := hall0 (k - countPos k exps) hlt
          omega
      rw [hc0, Nat.sub_zero]
      refine ⟨?_, fun i hi1 hi2 => by omega⟩
      intro i hi
      by_cases hik : i = k
      · subst hik; exact hk0
      · exact hall0 i (by omega)

private lemma zm {p m r ρ : Nat} {M : MatQ} {exps : Nat → Nat}
    (hp : IsPrimeNat p) (hSNF : HasSNF p m r M ρ exps) : MatRankQ m r M ρ := by
  rcases hSNF with ⟨hρm, hρr, _, U, V, hU, hV, hEq⟩
  let D : MatQ := fun i j => if i == j then (if i < ρ then powPInv p (exps i) else 1) else 0
  let Dinv : MatQ := fun i j => if i == j then (if i < ρ then powP p (exps i) else 1) else 0
  have hD : IsInvMatQ m D := by
    refine ⟨Dinv, ?_, ?_⟩
    · intro i j hi _
      simp only [matMulQ]
      have hs := qX hi (fun t => D i t * Dinv t j) (by
        intro t _ ht
        unfold D
        simp only [beq_false_of_ne (Ne.symm ht), Bool.false_eq_true, ↓reduceIte]
        exact qL _)
      refine qA hs ?_
      unfold D Dinv matIdQ
      by_cases hij : i = j
      · subst hij
        simp only [beq_self_eq_true, ↓reduceIte]
        by_cases hlt : i < ρ
        · simp only [hlt, ↓reduceIte]
          exact qA (qU _ _) (powP_mul_inv hp (exps i))
        · simp only [hlt, ↓reduceIte]; exact qw 1
      · simp only [beq_self_eq_true, beq_false_of_ne hij, Bool.false_eq_true, ↓reduceIte]
        exact qI _
    · intro i j hi _
      simp only [matMulQ]
      have hs := qX hi (fun t => Dinv i t * D t j) (by
        intro t _ ht
        unfold Dinv
        simp only [beq_false_of_ne (Ne.symm ht), Bool.false_eq_true, ↓reduceIte]
        exact qL _)
      refine qA hs ?_
      unfold D Dinv matIdQ
      by_cases hij : i = j
      · subst hij
        simp only [beq_self_eq_true, ↓reduceIte]
        by_cases hlt : i < ρ
        · simp only [hlt, ↓reduceIte]
          exact powP_mul_inv hp (exps i)
        · simp only [hlt, ↓reduceIte]; exact qw 1
      · simp only [beq_self_eq_true, beq_false_of_ne hij, Bool.false_eq_true, ↓reduceIte]
        exact qI _
  refine ⟨hρm, hρr, matMulQ m D U, V, isInvMatQ_mul hD (isInvMatQ_of_isInvMatLoc hU),
    isInvMatQ_of_isInvMatLoc hV, ?_⟩
  have h1 : MatEqQ m r (matMulQ r (matMulQ m (matMulQ m D U) M) V)
      (matMulQ m D (matMulQ r (matMulQ m U M) V)) :=
    qG (qH (qO D U M) (qR r r V))
      (qO D (matMulQ m U M) V)
  refine qG h1 (qG (qH (qR m m D) hEq) ?_)
  intro i j hi _
  simp only [matMulQ]
  have hs := qX hi (fun t => D i t * diagPowQ p ρ exps t j) (by
    intro t _ ht
    unfold D
    simp only [beq_false_of_ne (Ne.symm ht), Bool.false_eq_true, ↓reduceIte]
    exact qL _)
  refine qA hs ?_
  unfold D diagPowQ diagIdQ
  by_cases hij : i = j
  · subst hij
    by_cases hlt : i < ρ
    · simp only [beq_self_eq_true, Bool.true_and, hlt, decide_true, ↓reduceIte]
      exact qA (qU _ _) (powP_mul_inv hp (exps i))
    · simp only [beq_self_eq_true, Bool.true_and, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact qw 0
  · simp only [beq_self_eq_true, beq_false_of_ne hij, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact qI _

private lemma zc {p m r ρ : Nat} {M : MatQ} {exps : Nat → Nat}
    (hp : IsPrimeNat p) (hM : IsLocIntMat p m r M) (hSNF : HasSNF p m r M ρ exps) :
    MatRankFp p m r (redModMat p M) (ρ - countPos ρ exps) := by
  rcases hSNF with ⟨hρm, hρr, hmono, U, V, hU, hV, hEq⟩
  rcases countPos_mono_cutoff hmono with ⟨h0, h1⟩
  refine ⟨by omega, by omega, redModMat p U, redModMat p V,
    isInvMatFp_of_isInvMatLoc hp hU, isInvMatFp_of_isInvMatLoc hp hV, ?_⟩
  have hUM : IsLocIntMat p m r (matMulQ m U M) := zp hp hU.1 hM
  have hUMV : IsLocIntMat p m r (matMulQ r (matMulQ m U M) V) := zp hp hUM hV.1
  have hred : MatEqFp p m r (matMulFp p r (matMulFp p m (redModMat p U) (redModMat p M)) (redModMat p V))
      (redModMat p (diagPowQ p ρ exps)) := by
    refine qk (zJ (ze (redModMat_mul hp hU.1 hM)) (zr p r r _)) ?_
    refine qk (ze (redModMat_mul hp hUM hV.1)) ?_
    exact redModMat_congr hp hUMV hEq
  refine qk hred ?_
  intro i j _ _
  unfold redModMat diagPowQ diagIdFp
  by_cases hij : i = j
  · subst hij
    by_cases hlt : i < ρ
    · simp only [beq_self_eq_true, Bool.true_and, hlt, decide_true, ↓reduceIte]
      rw [redMod_pow hp]
      by_cases hcut : i < ρ - countPos ρ exps
      · simp only [hcut, decide_true, ↓reduceIte, h0 i hcut]
      · simp only [hcut, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hge1 := h1 i (by omega) hlt
        have hne0 : exps i ≠ 0 := by omega
        simp [hne0]
    · have hnot : ¬ (i < ρ - countPos ρ exps) := by omega
      simp only [beq_self_eq_true, Bool.true_and, hlt, hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h0 : redMod p 0 = 0 := zd hp 0
      rw [h0]
  · simp only [beq_false_of_ne hij, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have h0 : redMod p 0 = 0 := zd hp 0
    rw [h0]

end SmithNormalForm

section ChevalleyEilenbergComplex

private def qT : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ qT (y :: rest)

private lemma qu {x : Nat} {xs : List Nat} (h : qT (x :: xs)) :
    qT xs := by
  cases xs with
  | nil => trivial
  | cons y ys => exact h.2

private lemma qr {x : Nat} {xs : List Nat} (h : qT (x :: xs)) :
    ∀ y, y ∈ xs → x < y := by
  induction xs generalizing x with
  | nil => intro y hy; cases hy
  | cons y ys ih =>
    intro z hz
    cases hz with
    | head => exact h.1
    | tail _ hmem => exact Nat.lt_trans h.1 (ih h.2 z hmem)

private lemma zE {x : Nat} {xs : List Nat} :
    qT (x :: xs) ↔ (∀ y, y ∈ xs → x < y) ∧ qT xs := by
  constructor
  · intro h; exact ⟨qr h, qu h⟩
  · rintro ⟨hlt, hinc⟩
    cases xs with
    | nil => trivial
    | cons y ys => exact ⟨hlt y (List.Mem.head _), hinc⟩

private lemma isStrictInc_append {l₁ l₂ : List Nat}
    (h1 : qT l₁) (h2 : qT l₂)
    (hcross : ∀ x, x ∈ l₁ → ∀ y, y ∈ l₂ → x < y) :
    qT (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact h2
  | cons x xs ih =>
    simp only [List.cons_append]
    rw [zE]
    refine ⟨?_, ih (qu h1) (fun a ha b hb => hcross a (List.Mem.tail _ ha) b hb)⟩
    intro y hy
    cases List.mem_append.mp hy with
    | inl hmem => exact qr h1 y hmem
    | inr hmem => exact hcross x (List.Mem.head _) y hmem

private lemma isStrictInc_filter {l : List Nat} (h : qT l) (p : Nat → Bool) :
    qT (l.filter p) := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.filter]
    cases hp : p x with
    | false => exact ih (qu h)
    | true =>
      rw [zE]
      refine ⟨?_, ih (qu h)⟩
      intro y hy
      exact qr h y (List.mem_filter.mp hy).1

private lemma isStrictInc_append_singleton {l : List Nat} {n : Nat}
    (h : qT l) (hlt : ∀ x, x ∈ l → x < n) :
    qT (l ++ [n]) :=
  isStrictInc_append h trivial (fun x hx y hy => by
    cases hy with
    | head => exact hlt x hx
    | tail _ h0 => cases h0)

private lemma zj (n q : Nat) : (incTuples n q).length = binom n q := by
  induction n generalizing q with
  | zero =>
    cases q with
    | zero => rfl
    | succ q' => rfl
  | succ n' ih =>
    cases q with
    | zero => rfl
    | succ q' =>
      simp only [incTuples, binom, List.length_append, List.length_map, ih]

private lemma zT (n q : Nat) :
    ∀ l, l ∈ incTuples n q → l.length = q ∧ qT l ∧ ∀ x, x ∈ l → x < n := by
  induction n generalizing q with
  | zero =>
    cases q with
    | zero =>
      intro l hl
      cases hl with
      | head => exact ⟨rfl, trivial, fun _ h => by cases h⟩
      | tail _ h0 => cases h0
    | succ q' =>
      intro l hl; cases hl
  | succ n' ih =>
    cases q with
    | zero =>
      intro l hl
      cases hl with
      | head => exact ⟨rfl, trivial, fun _ h => by cases h⟩
      | tail _ h0 => cases h0
    | succ q' =>
      intro l hl
      unfold incTuples at hl
      cases List.mem_append.mp hl with
      | inl h1 =>
        rcases ih (q' + 1) l h1 with ⟨hlen, hinc, hlt⟩
        exact ⟨hlen, hinc, fun x hx => Nat.lt_succ_of_lt (hlt x hx)⟩
      | inr h2 =>
        rcases List.mem_map.mp h2 with ⟨l', hl', rfl⟩
        rcases ih q' l' hl' with ⟨hlen, hinc, hlt⟩
        refine ⟨by simp [hlen], isStrictInc_append_singleton hinc hlt, ?_⟩
        intro x hx
        cases List.mem_append.mp hx with
        | inl hx1 => exact Nat.lt_succ_of_lt (hlt x hx1)
        | inr hx2 =>
          cases hx2 with
          | head => exact Nat.lt_succ_self n'
          | tail _ h0 => cases h0

private lemma list_init_last_of_ne_nil {α : Type} :
    ∀ (l : List α), l ≠ [] → ∃ (init : List α) (last : α), l = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ =>
    let ⟨init, last, heq⟩ := list_init_last_of_ne_nil (y :: rest) (by intro h; cases h)
    ⟨x :: init, last, by rw [heq]; rfl⟩

private lemma isStrictInc_of_append_singleton {l : List Nat} {m : Nat}
    (h : qT (l ++ [m])) : qT l ∧ ∀ x, x ∈ l → x < m := by
  induction l with
  | nil => exact ⟨trivial, fun _ hx => by cases hx⟩
  | cons x xs ih =>
    simp only [List.cons_append] at h
    have hlt_all := qr h
    rcases ih (qu h) with ⟨hinc_xs, hlt_xs⟩
    refine ⟨(zE).mpr ⟨fun y hy => hlt_all y (List.mem_append.mpr (Or.inl hy)), hinc_xs⟩, ?_⟩
    intro z hz
    cases hz with
    | head => exact hlt_all m (List.mem_append.mpr (Or.inr (List.Mem.head _)))
    | tail _ hmem => exact hlt_xs z hmem

private lemma incTuples_complete (n q : Nat) :
    ∀ l, l.length = q → qT l → (∀ x, x ∈ l → x < n) → l ∈ incTuples n q := by
  induction n generalizing q with
  | zero =>
    intro l hlen _ hlt
    cases l with
    | nil =>
      subst hlen; exact List.Mem.head _
    | cons x xs =>
      have := hlt x (List.Mem.head _); omega
  | succ n' ih =>
    cases q with
    | zero =>
      intro l hlen _ _
      cases l with
      | nil => exact List.Mem.head _
      | cons _ _ => simp at hlen
    | succ q' =>
      intro l hlen hinc hlt
      have hne : l ≠ [] := by intro h; subst h; simp at hlen
      rcases list_init_last_of_ne_nil l hne with ⟨init, last, rfl⟩
      rcases isStrictInc_of_append_singleton hinc with ⟨hinc_init, hlt_init_last⟩
      have hlast_lt : last < n' + 1 := hlt last (List.mem_append.mpr (Or.inr (List.Mem.head _)))
      unfold incTuples
      by_cases hlast_eq : last = n'
      · subst hlast_eq
        apply List.mem_append.mpr
        right
        apply List.mem_map.mpr
        refine ⟨init, ih q' init (by simp at hlen; omega) hinc_init hlt_init_last, rfl⟩
      · apply List.mem_append.mpr
        left
        have hlast_lt' : last < n' := by omega
        apply ih (q' + 1) (init ++ [last]) hlen hinc
        intro x hx
        cases List.mem_append.mp hx with
        | inl h1 => exact Nat.lt_trans (hlt_init_last x h1) hlast_lt'
        | inr h2 =>
          cases h2 with
          | head => exact hlast_lt'
          | tail _ h0 => cases h0

private lemma qq {α : Type} (l : List α) (d : α) :
    ∀ i, i < l.length → l.getD i d ∈ l := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero => exact List.Mem.head _
    | succ i' =>
      simp only [List.getD, List.getElem?_cons_succ]
      exact List.Mem.tail _ (ih i' (by simp at hi; omega))

private lemma list_exists_getD_of_mem {α : Type} (d : α) :
    ∀ (l : List α) (x : α), x ∈ l → ∃ i, i < l.length ∧ l.getD i d = x := by
  intro l x hx
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    cases hx with
    | head => exact ⟨0, Nat.succ_pos _, rfl⟩
    | tail _ hmem =>
      rcases ih hmem with ⟨i, hi, heq⟩
      exact ⟨i + 1, Nat.succ_lt_succ hi, heq⟩

private lemma zo {α : Type} (l₁ l₂ : List α) (d : α) {i : Nat}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  induction l₁ generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih (by simp at hi; omega)

private lemma zf {α : Type} (l₁ l₂ : List α) (d : α) {i : Nat}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  induction l₁ generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ i' =>
      simp only [List.cons_append, List.getD, List.getElem?_cons_succ, List.length_cons,
        Nat.succ_sub_succ_eq_sub]
      exact ih (by simp at hi; omega)

private lemma list_getD_map {α β : Type} (f : α → β) (l : List α) (da : α) (db : β) {i : Nat}
    (hi : i < l.length) : (l.map f).getD i db = f (l.getD i da) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih (by simp at hi; omega)

private lemma incTuples_injective (n q : Nat) :
    ∀ i j, i < (incTuples n q).length → j < (incTuples n q).length →
      (incTuples n q).getD i [] = (incTuples n q).getD j [] → i = j := by
  induction n generalizing q with
  | zero =>
    cases q with
    | zero => intro i j hi hj _; simp [incTuples] at hi hj; omega
    | succ q' => intro i _ hi _ _; simp [incTuples] at hi
  | succ n' ih =>
    cases q with
    | zero => intro i j hi hj _; simp [incTuples] at hi hj; omega
    | succ q' =>
      intro i j hi hj heq
      unfold incTuples at hi hj heq
      rw [List.length_append, List.length_map] at hi hj
      let L₁ := incTuples n' (q' + 1)
      let L₂ := (incTuples n' q').map (fun l => l ++ [n'])
      have hL1len : L₁.length = (incTuples n' (q' + 1)).length := rfl
      have hL2len : L₂.length = (incTuples n' q').length := List.length_map _
      by_cases hi1 : i < L₁.length
      · by_cases hj1 : j < L₁.length
        · rw [zo L₁ L₂ [] hi1, zo L₁ L₂ [] hj1] at heq
          exact ih (q' + 1) i j hi1 hj1 heq
        · rw [zo L₁ L₂ [] hi1, zf L₁ L₂ [] (by omega)] at heq
          have hmem1 := qq L₁ [] i hi1
          have hlt1 := (zT n' (q' + 1) _ hmem1).2.2
          have hmem2 := qq L₂ [] (j - L₁.length) (by omega)
          rcases List.mem_map.mp hmem2 with ⟨l', _, hl'⟩
          rw [← hl'] at heq
          have hn_in : n' ∈ L₁.getD i [] := by rw [heq]; exact List.mem_append.mpr (Or.inr (List.Mem.head _))
          have := hlt1 n' hn_in; omega
      · by_cases hj1 : j < L₁.length
        · rw [zf L₁ L₂ [] (by omega), zo L₁ L₂ [] hj1] at heq
          have hmem1 := qq L₁ [] j hj1
          have hlt1 := (zT n' (q' + 1) _ hmem1).2.2
          have hmem2 := qq L₂ [] (i - L₁.length) (by omega)
          rcases List.mem_map.mp hmem2 with ⟨l', _, hl'⟩
          rw [← hl'] at heq
          have hn_in : n' ∈ L₁.getD j [] := by rw [← heq]; exact List.mem_append.mpr (Or.inr (List.Mem.head _))
          have := hlt1 n' hn_in; omega
        · rw [zf L₁ L₂ [] (by omega), zf L₁ L₂ [] (by omega)] at heq
          have hi2 : i - L₁.length < (incTuples n' q').length := by omega
          have hj2 : j - L₁.length < (incTuples n' q').length := by omega
          rw [list_getD_map _ _ [] [] hi2, list_getD_map _ _ [] [] hj2] at heq
          have hcancel : (incTuples n' q').getD (i - L₁.length) [] =
              (incTuples n' q').getD (j - L₁.length) [] :=
            List.append_cancel_right heq
          have hsub := ih q' (i - L₁.length) (j - L₁.length) hi2 hj2 hcancel
          omega

private lemma zG {p n : Nat} {c : Nat → Nat → Nat → RatQ}
    (hp : IsPrimeNat p) (hLie : IsLieAlgFamily p n c) (q : Nat) :
    IsLocIntMat p (binom n (q + 1)) (binom n q) (ceMatrix n c q) := by
  intro rIdx cIdx hr _
  unfold ceMatrix ceEntry sumPairs
  have hr' : rIdx < (incTuples n (q + 1)).length := by rw [zj]; exact hr
  have hmem := qq (incTuples n (q + 1)) [] rIdx hr'
  rcases zT n (q + 1) _ hmem with ⟨_, _, hlt⟩
  apply isLocInt_sumRatQ hp
  intro b hb
  apply isLocInt_sumRatQ hp
  intro a ha
  apply isLocInt_sumRatQ hp
  intro m hm
  have ha_lt : ((incTuples n (q + 1)).getD rIdx []).getD a 0 < n :=
    hlt _ (qq _ 0 a (Nat.lt_trans ha hb))
  have hb_lt : ((incTuples n (q + 1)).getD rIdx []).getD b 0 < n :=
    hlt _ (qq _ 0 b hb)
  exact isLocInt_mul hp (zF hp _) (hLie.1 _ _ m ha_lt hb_lt hm)

-- eraseAt, swapAdj, insSorted, sortWithSign, evalAlt

private def eraseAt : Nat → List Nat → List Nat
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: eraseAt k xs

private lemma zW (k : Nat) (l : List Nat) :
    (eraseAt k l).length = if k < l.length then l.length - 1 else l.length := by
  induction l generalizing k with
  | nil => simp [eraseAt]
  | cons x xs ih =>
    cases k with
    | zero => simp [eraseAt]
    | succ k' =>
      simp only [eraseAt, List.length_cons, ih]
      by_cases h : k' < xs.length
      · have h' : k' + 1 < xs.length + 1 := Nat.succ_lt_succ h
        simp only [h, h', ↓reduceIte]; omega
      · have h' : ¬ (k' + 1 < xs.length + 1) := by omega
        simp only [h, h', ↓reduceIte]

private lemma eraseAt_getD (k : Nat) (l : List Nat) (d : Nat) (i : Nat) :
    (eraseAt k l).getD i d = if i < k then l.getD i d else l.getD (i + 1) d := by
  induction l generalizing k i with
  | nil => simp [eraseAt]
  | cons x xs ih =>
    cases k with
    | zero => simp [eraseAt]
    | succ k' =>
      cases i with
      | zero => simp [eraseAt]
      | succ i' =>
        simp only [eraseAt, List.getD, List.getElem?_cons_succ]
        have h := ih k' i'
        simp only [List.getD] at h
        rw [h]
        by_cases hlt : i' < k'
        · have hlt' : i' + 1 < k' + 1 := Nat.succ_lt_succ hlt
          simp [hlt, hlt']
        · have hlt' : ¬ (i' + 1 < k' + 1) := by omega
          simp [hlt, hlt']

private lemma eraseAt_mem {k : Nat} {l : List Nat} {x : Nat} (hx : x ∈ eraseAt k l) : x ∈ l := by
  induction l generalizing k with
  | nil => simp [eraseAt] at hx
  | cons y ys ih =>
    cases k with
    | zero => exact List.Mem.tail y hx
    | succ k' =>
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.Mem.tail y (ih hmem)

private lemma eraseAt_isStrictInc {k : Nat} {l : List Nat} (h : qT l) :
    qT (eraseAt k l) := by
  induction l generalizing k with
  | nil => simp [eraseAt, qT]
  | cons x xs ih =>
    cases k with
    | zero => exact qu h
    | succ k' =>
      rw [eraseAt, zE]
      refine ⟨fun y hy => qr h y (eraseAt_mem hy), ih (qu h)⟩

private lemma zM {a b : Nat} (hab : a < b) (l : List Nat) :
    eraseAt a (eraseAt b l) = eraseAt (b - 1) (eraseAt a l) := by
  induction l generalizing a b with
  | nil => simp [eraseAt]
  | cons x xs ih =>
    cases b with
    | zero => omega
    | succ b' =>
      cases a with
      | zero => simp [eraseAt]
      | succ a' =>
        simp only [eraseAt, Nat.succ_sub_one]
        cases b' with
        | zero => omega
        | succ b'' =>
          have h := ih (a := a') (b := b'' + 1) (by omega)
          simp only [Nat.succ_sub_one] at h
          rw [h]; rfl

private lemma filterMap_zipIdx_eraseTwo (off a b : Nat) (hab : a < b) (l : List Nat) :
    (l.zipIdx off).filterMap (fun pair => if pair.2 == a || pair.2 == b then none else some pair.1) =
    if off ≤ a then eraseAt (a - off) (eraseAt (b - off) l)
    else if off ≤ b then eraseAt (b - off) l
    else l := by
  induction l generalizing off with
  | nil =>
    simp only [List.zipIdx, List.filterMap]
    by_cases h1 : off ≤ a
    · simp [h1, eraseAt]
    · by_cases h2 : off ≤ b
      · simp [h1, h2, eraseAt]
      · simp [h1, h2]
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.filterMap_cons]
    by_cases h1 : off = a
    · subst h1
      have hle1 : off ≤ off := Nat.le_refl _
      have hne : ¬ (off + 1 ≤ off) := by omega
      have hle2 : off + 1 ≤ b := by omega
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hle1, Nat.sub_self, ih, hne, hle2]
      cases hbm : b - off with
      | zero => omega
      | succ d =>
        have hd : b - (off + 1) = d := by omega
        rw [hd]; rfl
    · by_cases h2 : off = b
      · subst h2
        have hne1 : ¬ (off ≤ a) := by omega
        have hle2 : off ≤ off := Nat.le_refl _
        have hne2 : ¬ (off + 1 ≤ a) := by omega
        have hne3 : ¬ (off + 1 ≤ off) := by omega
        simp only [beq_false_of_ne h1, beq_self_eq_true, Bool.false_or, ↓reduceIte,
          hne1, hle2, Nat.sub_self, ih, hne2, hne3, eraseAt]
      · simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, ih]
        by_cases hle1 : off ≤ a
        · have hle1' : off + 1 ≤ a := by omega
          simp only [hle1, hle1', ↓reduceIte]
          cases ha : a - off with
          | zero => omega
          | succ da =>
            cases hb : b - off with
            | zero => omega
            | succ db =>
              have hda : a - (off + 1) = da := by omega
              have hdb : b - (off + 1) = db := by omega
              rw [hda, hdb]; rfl
        · by_cases hle2 : off ≤ b
          · have hne1' : ¬ (off + 1 ≤ a) := by omega
            have hle2' : off + 1 ≤ b := by omega
            simp only [hle1, hle2, hne1', hle2', ↓reduceIte]
            cases hb : b - off with
            | zero => omega
            | succ db =>
              have hdb : b - (off + 1) = db := by omega
              rw [hdb]; rfl
          · have hne1' : ¬ (off + 1 ≤ a) := by omega
            have hne2' : ¬ (off + 1 ≤ b) := by omega
            simp only [hle1, hle2, hne1', hne2', ↓reduceIte]

private lemma qV {a b : Nat} (hab : a < b) (l : List Nat) :
    eraseTwo l a b = eraseAt a (eraseAt b l) := by
  unfold eraseTwo
  have h := filterMap_zipIdx_eraseTwo 0 a b hab l
  simp only [Nat.zero_le, Nat.sub_zero, ↓reduceIte] at h
  exact h

private lemma eraseTwo_length {a b : Nat} (hab : a < b) {l : List Nat} (hb : b < l.length) :
    (eraseTwo l a b).length = l.length - 2 := by
  rw [qV hab, zW, zW]
  simp only [hb, ↓reduceIte]
  have ha : a < l.length - 1 := by omega
  simp only [ha, ↓reduceIte]; omega

private lemma eraseTwo_isStrictInc {a b : Nat} (hab : a < b) {l : List Nat} (h : qT l) :
    qT (eraseTwo l a b) := by
  rw [qV hab]
  exact eraseAt_isStrictInc (eraseAt_isStrictInc h)

private lemma eraseTwo_mem {a b : Nat} (hab : a < b) {l : List Nat} {x : Nat}
    (hx : x ∈ eraseTwo l a b) : x ∈ l := by
  rw [qV hab] at hx
  exact eraseAt_mem (eraseAt_mem hx)

private def qh (rest : List Nat) (m : Nat) : List Nat :=
  rest.filter (fun x => x < m) ++ (m :: rest.filter (fun x => m < x))

private def insParity (rest : List Nat) (m : Nat) : Int :=
  if (rest.filter (fun x => x < m)).length % 2 == 0 then 1 else -1

private lemma insSorted_length {rest : List Nat} {m : Nat} (hinc : qT rest)
    (hnot : rest.contains m = false) : (qh rest m).length = rest.length + 1 := by
  unfold qh
  rw [List.length_append, List.length_cons]
  have hsum : (rest.filter (fun x => x < m)).length + (rest.filter (fun x => m < x)).length = rest.length := by
    induction rest with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.contains_cons, Bool.or_eq_false_iff] at hnot
      have hne : m ≠ x := fun h => by subst h; simp at hnot
      have ih' := ih (qu hinc) hnot.2
      simp only [List.filter_cons, List.length_cons]
      by_cases hlt : x < m
      · have hgt : ¬ (m < x) := by omega
        simp only [decide_eq_true hlt, decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · have hgt : m < x := by omega
        simp only [decide_eq_false hlt, decide_eq_true hgt, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
  omega

private lemma insSorted_isStrictInc {rest : List Nat} {m : Nat} (hinc : qT rest) :
    qT (qh rest m) := by
  unfold qh
  apply isStrictInc_append (isStrictInc_filter hinc _)
  · rw [zE]
    refine ⟨fun y hy => by
      have h := (List.mem_filter.mp hy).2
      exact of_decide_eq_true h, isStrictInc_filter hinc _⟩
  · intro x hx y hy
    have hxm : x < m := of_decide_eq_true (List.mem_filter.mp hx).2
    cases hy with
    | head => exact hxm
    | tail _ hmem =>
      have hmy : m < y := of_decide_eq_true (List.mem_filter.mp hmem).2
      exact Nat.lt_trans hxm hmy

private lemma insSorted_mem {rest : List Nat} {m x : Nat} (hx : x ∈ qh rest m) :
    x = m ∨ x ∈ rest := by
  unfold qh at hx
  cases List.mem_append.mp hx with
  | inl h1 => exact Or.inr (List.mem_filter.mp h1).1
  | inr h2 =>
    cases h2 with
    | head => exact Or.inl rfl
    | tail _ h3 => exact Or.inr (List.mem_filter.mp h3).1

private lemma qb (l : List Nat) (x : Nat) :
    l.contains x = true ↔ x ∈ l := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]

private lemma zt {rest : List Nat} {m x : Nat}
    (hnot : rest.contains m = false) : x ∈ qh rest m ↔ x = m ∨ x ∈ rest := by
  constructor
  · exact insSorted_mem
  · rintro (rfl | hmem)
    · unfold qh; exact List.mem_append.mpr (Or.inr (List.Mem.head _))
    · have hne : x ≠ m := by
        intro heq; subst heq
        have := (qb rest x).mpr hmem
        rw [hnot] at this; cases this
      unfold qh
      by_cases hlt : x < m
      · exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hmem, decide_eq_true hlt⟩))
      · have hgt : m < x := by omega
        exact List.mem_append.mpr (Or.inr (List.Mem.tail _ (List.mem_filter.mpr ⟨hmem, decide_eq_true hgt⟩)))

private def ql : List Nat → Option (Int × List Nat)
  | [] => some (1, [])
  | x :: xs =>
    match ql xs with
    | none => none
    | some (sgn, ys) =>
      if ys.contains x then none
      else some (sgn * insParity ys x, qh ys x)

private lemma sortWithSign_spec : ∀ l s ys, ql l = some (s, ys) →
    qT ys ∧ (s = 1 ∨ s = -1) := by
  intro l
  induction l with
  | nil =>
    intro s ys h
    simp only [ql] at h; cases h
    exact ⟨trivial, Or.inl rfl⟩
  | cons x xs ih =>
    intro s ys h
    simp only [ql] at h
    cases hxs : ql xs with
    | none => rw [hxs] at h; cases h
    | some pair =>
      rcases pair with ⟨sgn, zs⟩
      rw [hxs] at h
      rcases ih sgn zs hxs with ⟨hinc, hsgn⟩
      by_cases hc : zs.contains x = true
      · simp only [hc, ↓reduceIte] at h; cases h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        cases h
        refine ⟨insSorted_isStrictInc hinc, ?_⟩
        unfold insParity
        by_cases hp : ((zs.filter (fun y => y < x)).length % 2 == 0) = true
        · simp only [hp, ↓reduceIte, Int.mul_one]; exact hsgn
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          rcases hsgn with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl

private lemma sortWithSign_of_inc {l : List Nat} (hinc : qT l) :
    ql l = some (1, l) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [ql, ih (qu hinc)]
    have hnot : xs.contains x = false := by
      cases hc : xs.contains x with
      | false => rfl
      | true =>
        have hmem := (qb xs x).mp hc
        have := qr hinc x hmem
        omega
    have hall := qr hinc
    have hflt1 : xs.filter (fun y => y < x) = [] := by
      clear ih hinc hnot
      induction xs with
      | nil => rfl
      | cons y ys ihy =>
        have hxy := hall y (List.Mem.head _)
        have hnotlt : ¬ (y < x) := by omega
        simp only [List.filter_cons, decide_eq_false hnotlt, Bool.false_eq_true, ↓reduceIte]
        exact ihy (fun z hz => hall z (List.Mem.tail _ hz))
    have hflt2 : xs.filter (fun y => x < y) = xs := by
      clear ih hinc hnot hflt1
      induction xs with
      | nil => rfl
      | cons y ys ihy =>
        have hxy := hall y (List.Mem.head _)
        simp only [List.filter_cons, decide_eq_true hxy, ↓reduceIte]
        congr 1
        exact ihy (fun z hz => hall z (List.Mem.tail _ hz))
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, insParity, qh, hflt1, hflt2,
      List.length_nil, Nat.zero_mod, beq_self_eq_true, Int.mul_one, List.nil_append]

private lemma filter_insSorted_lt {ys : List Nat} {x y : Nat} (hxy : x < y)
    (hnotx : ys.contains x = false) (hnoty : ys.contains y = false) :
    ((qh ys x).filter (fun z => z < y)).length = (ys.filter (fun z => z < y)).length + 1 ∧
    ((qh ys y).filter (fun z => z < x)).length = (ys.filter (fun z => z < x)).length := by
  have h1 : ∀ l : List Nat, l.contains x = false → l.contains y = false →
      ((l.filter (fun z => z < x) ++ (x :: l.filter (fun z => x < z))).filter (fun z => z < y)).length =
      (l.filter (fun z => z < y)).length + 1 := by
    intro l hnx hny
    rw [List.filter_append, List.length_append, List.filter_cons, decide_eq_true hxy,
      if_pos rfl, List.length_cons]
    induction l with
    | nil => simp
    | cons a as iha =>
      simp only [List.contains_cons, Bool.or_eq_false_iff] at hnx hny
      have hne_x : a ≠ x := fun h => by subst h; simp at hnx
      have hne_y : a ≠ y := fun h => by subst h; simp at hny
      have hih := iha hnx.2 hny.2
      simp only [List.filter_cons]
      by_cases hax : a < x
      · have hay : a < y := Nat.lt_trans hax hxy
        have hnotxa : ¬ (x < a) := by omega
        simp only [decide_eq_true hax, decide_eq_true hay, decide_eq_false hnotxa,
          Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.length_cons]; omega
      · have hxa : x < a := by omega
        by_cases hay : a < y
        · simp only [decide_eq_false hax, decide_eq_true hxa, decide_eq_true hay,
            Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.length_cons]; omega
        · simp only [decide_eq_false hax, decide_eq_true hxa, decide_eq_false hay,
            Bool.false_eq_true, ↓reduceIte, List.filter_cons]; omega
  have h2 : ∀ l : List Nat, l.contains y = false →
      ((l.filter (fun z => z < y) ++ (y :: l.filter (fun z => y < z))).filter (fun z => z < x)).length =
      (l.filter (fun z => z < x)).length := by
    intro l hny
    have hnotyx : ¬ (y < x) := by omega
    rw [List.filter_append, List.length_append, List.filter_cons, decide_eq_false hnotyx,
      if_neg (by decide)]
    induction l with
    | nil => simp
    | cons a as iha =>
      simp only [List.contains_cons, Bool.or_eq_false_iff] at hny
      have hne_y : a ≠ y := fun h => by subst h; simp at hny
      have hih := iha hny.2
      simp only [List.filter_cons]
      by_cases hay : a < y
      · have hnotya : ¬ (y < a) := by omega
        by_cases hax : a < x
        · simp only [decide_eq_true hay, decide_eq_false hnotya, decide_eq_true hax,
            Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.length_cons]; omega
        · simp only [decide_eq_true hay, decide_eq_false hnotya, decide_eq_false hax,
            Bool.false_eq_true, ↓reduceIte, List.filter_cons]; omega
      · have hya : y < a := by omega
        have hnotax : ¬ (a < x) := by omega
        simp only [decide_eq_false hay, decide_eq_true hya, decide_eq_false hnotax,
          Bool.false_eq_true, ↓reduceIte, List.filter_cons]; omega
  exact ⟨h1 ys hnotx hnoty, h2 ys hnoty⟩

private lemma qs (l : List Nat) (p q r : Nat → Bool)
    (h : ∀ a, (p a && q a) = r a) : (l.filter p).filter q = l.filter r := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons]
    have ha := h a
    cases hp : p a <;> cases hq : q a <;> simp_all

private lemma insSorted_comm {ys : List Nat} {x y : Nat} (hxy : x < y) :
    qh (qh ys x) y = qh (qh ys y) x := by
  unfold qh
  have hnotyx : ¬ (y < x) := by omega
  rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append]
  simp only [List.filter_cons, decide_eq_true hxy, decide_eq_false hnotyx,
    Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append]
  have hf1 : (ys.filter (fun z => z < x)).filter (fun z => z < y) = ys.filter (fun z => z < x) :=
    qs ys _ _ _ (fun a => by
      by_cases h : a < x
      · have h2 : a < y := by omega
        simp [h, h2]
      · simp [h])
  have hf2 : (ys.filter (fun z => z < y)).filter (fun z => z < x) = ys.filter (fun z => z < x) :=
    qs ys _ _ _ (fun a => by
      by_cases h : a < x
      · have h2 : a < y := by omega
        simp [h, h2]
      · simp [h])
  have hf3 : (ys.filter (fun z => x < z)).filter (fun z => z < y) =
      (ys.filter (fun z => z < y)).filter (fun z => x < z) := by
    rw [qs ys _ _ (fun z => decide (x < z) && decide (z < y)) (fun _ => rfl)]
    rw [qs ys _ _ (fun z => decide (x < z) && decide (z < y)) (fun a => Bool.and_comm _ _)]
  have hf4 : (ys.filter (fun z => z < x)).filter (fun z => y < z) = [] := by
    rw [qs ys _ _ (fun _ => false) (fun a => by
      by_cases h : a < x
      · have h2 : ¬ y < a := by omega
        simp [h, h2]
      · simp [h])]
    clear hf1 hf2 hf3; induction ys with | nil => rfl | cons _ _ ih => simp [ih]
  have hf4b : (ys.filter (fun z => y < z)).filter (fun z => z < x) = [] := by
    rw [qs ys _ _ (fun _ => false) (fun a => by
      by_cases h : y < a
      · have h2 : ¬ a < x := by omega
        simp [h, h2]
      · simp [h])]
    clear hf1 hf2 hf3 hf4; induction ys with | nil => rfl | cons _ _ ih => simp [ih]
  have hf5 : (ys.filter (fun z => x < z)).filter (fun z => y < z) = ys.filter (fun z => y < z) :=
    qs ys _ _ _ (fun a => by
      by_cases h : y < a
      · have h2 : x < a := by omega
        simp [h, h2]
      · simp [h])
  have hf6 : (ys.filter (fun z => y < z)).filter (fun z => x < z) = ys.filter (fun z => y < z) :=
    qs ys _ _ _ (fun a => by
      by_cases h : y < a
      · have h2 : x < a := by omega
        simp [h, h2]
      · simp [h])
  rw [hf1, hf2, hf3, hf4, hf4b, hf5, hf6, List.nil_append, List.nil_append]

private def zi : Option (Int × List Nat) → Option (Int × List Nat)
  | none => none
  | some (s, ys) => some (-s, ys)

private lemma sortWithSign_cons_swap (x y : Nat) (xs : List Nat) :
    ql (x :: y :: xs) = zi (ql (y :: x :: xs)) := by
  simp only [ql]
  cases hxs : ql xs with
  | none => rfl
  | some pair =>
    rcases pair with ⟨sgn, ys⟩
    by_cases hx : ys.contains x = true
    · by_cases hy : ys.contains y = true
      · simp only [hx, hy, ↓reduceIte, zi]
      · have hnoty : ys.contains y = false := by cases hc : ys.contains y <;> simp_all
        have hmemx : x ∈ ys := (qb ys x).mp hx
        have hcx : (qh ys y).contains x = true :=
          (qb _ x).mpr ((zt hnoty).mpr (Or.inr hmemx))
        simp only [hx, hnoty, hcx, Bool.false_eq_true, ↓reduceIte, zi]
    · have hnotx : ys.contains x = false := by cases hc : ys.contains x <;> simp_all
      by_cases hy : ys.contains y = true
      · have hmemy : y ∈ ys := (qb ys y).mp hy
        have hcy : (qh ys x).contains y = true :=
          (qb _ y).mpr ((zt hnotx).mpr (Or.inr hmemy))
        simp only [hnotx, hy, hcy, Bool.false_eq_true, ↓reduceIte, zi]
      · have hnoty : ys.contains y = false := by cases hc : ys.contains y <;> simp_all
        by_cases hxy : x = y
        · subst hxy
          have hcx : (qh ys x).contains x = true :=
            (qb _ x).mpr ((zt hnotx).mpr (Or.inl rfl))
          simp only [hnotx, hcx, Bool.false_eq_true, ↓reduceIte, zi]
        · have hcx : (qh ys y).contains x = false := by
            cases hc : (qh ys y).contains x with
            | false => rfl
            | true =>
              rcases (zt hnoty).mp ((qb _ x).mp hc) with rfl | hm
              · exact absurd rfl hxy
              · have := (qb ys x).mpr hm; rw [hnotx] at this; cases this
          have hcy : (qh ys x).contains y = false := by
            cases hc : (qh ys x).contains y with
            | false => rfl
            | true =>
              rcases (zt hnotx).mp ((qb _ y).mp hc) with rfl | hm
              · exact absurd rfl hxy
              · have := (qb ys y).mpr hm; rw [hnoty] at this; cases this
          simp only [hnotx, hnoty, hcx, hcy, Bool.false_eq_true, ↓reduceIte, zi]
          by_cases hlt : x < y
          · have hcomm := insSorted_comm (ys := ys) hlt
            rcases filter_insSorted_lt hlt hnotx hnoty with ⟨hlen1, hlen2⟩
            rw [← hcomm]
            congr 1; congr 1
            unfold insParity
            rw [hlen1, hlen2]
            have hpar : ∀ a b : Nat,
                sgn * (if b % 2 == 0 then (1 : Int) else -1) * (if a % 2 == 0 then 1 else -1) =
                -(sgn * (if a % 2 == 0 then 1 else -1) * (if (b + 1) % 2 == 0 then 1 else -1)) := by
              intro a b
              by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
              · have hb1 : (b + 1) % 2 ≠ 0 := by omega
                simp [ha, hb, beq_false_of_ne hb1]
              · have hb1 : (b + 1) % 2 = 0 := by omega
                simp [ha, beq_false_of_ne hb, hb1]
              · have hb1 : (b + 1) % 2 ≠ 0 := by omega
                simp [beq_false_of_ne ha, hb, beq_false_of_ne hb1]
              · have hb1 : (b + 1) % 2 = 0 := by omega
                simp [beq_false_of_ne ha, beq_false_of_ne hb, hb1]
            exact hpar _ _
          · have hgt : y < x := by omega
            have hcomm := insSorted_comm (ys := ys) hgt
            rcases filter_insSorted_lt hgt hnoty hnotx with ⟨hlen1, hlen2⟩
            rw [hcomm]
            congr 1; congr 1
            unfold insParity
            rw [hlen1, hlen2]
            have hpar : ∀ a b : Nat,
                sgn * (if b % 2 == 0 then (1 : Int) else -1) * (if (a + 1) % 2 == 0 then 1 else -1) =
                -(sgn * (if a % 2 == 0 then 1 else -1) * (if b % 2 == 0 then 1 else -1)) := by
              intro a b
              by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
              · have ha1 : (a + 1) % 2 ≠ 0 := by omega
                simp [ha, hb, beq_false_of_ne ha1]
              · have ha1 : (a + 1) % 2 ≠ 0 := by omega
                simp [ha, beq_false_of_ne hb, beq_false_of_ne ha1]
              · have ha1 : (a + 1) % 2 = 0 := by omega
                simp [beq_false_of_ne ha, hb, ha1]
              · have ha1 : (a + 1) % 2 = 0 := by omega
                simp [beq_false_of_ne ha, beq_false_of_ne hb, ha1]
            exact hpar _ _

private def swapAdj : Nat → List Nat → List Nat
  | _, [] => []
  | _, [x] => [x]
  | 0, x :: y :: rest => y :: x :: rest
  | k + 1, x :: rest => x :: swapAdj k rest

private lemma zX (k x : Nat) (l : List Nat) :
    swapAdj (k + 1) (x :: l) = x :: swapAdj k l := by
  cases l with
  | nil => cases k <;> rfl
  | cons _ _ => rfl

private lemma sortWithSign_swapAdj (k : Nat) (l : List Nat) (hk : k + 1 < l.length) :
    ql (swapAdj k l) = zi (ql l) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases xs with
    | nil => simp at hk
    | cons y ys =>
      cases k with
      | zero => exact sortWithSign_cons_swap y x ys
      | succ k' =>
        simp only [swapAdj]
        have hlen : k' + 1 < (y :: ys).length := by simp only [List.length_cons] at hk ⊢; omega
        have hih := ih k' hlen
        change (match ql (swapAdj k' (y :: ys)) with
          | none => none
          | some (sgn, zs) => if zs.contains x then none else some (sgn * insParity zs x, qh zs x)) =
          zi (match ql (y :: ys) with
          | none => none
          | some (sgn, zs) => if zs.contains x then none else some (sgn * insParity zs x, qh zs x))
        rw [hih]
        cases ql (y :: ys) with
        | none => rfl
        | some pair =>
          rcases pair with ⟨sgn, zs⟩
          simp only [zi]
          by_cases hc : zs.contains x = true
          · simp only [hc, ↓reduceIte]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, Int.neg_mul]

private def evalAlt (f : List Nat → RatQ) (l : List Nat) : RatQ :=
  match ql l with
  | none => 0
  | some (s, l') => RatQ.ofInt s * f l'

private lemma evalAlt_of_inc (f : List Nat → RatQ) {l : List Nat} (hinc : qT l) :
    ratEq (evalAlt f l) (f l) := by
  unfold evalAlt
  rw [sortWithSign_of_inc hinc]
  exact qw _

private lemma evalAlt_cons_inc (f : List Nat → RatQ) {rest : List Nat} (hinc : qT rest) (m : Nat) :
    ratEq (evalAlt f (m :: rest))
      (if rest.contains m then 0 else RatQ.ofInt (insParity rest m) * f (qh rest m)) := by
  unfold evalAlt
  simp only [ql, sortWithSign_of_inc hinc]
  by_cases hc : rest.contains m = true
  · simp only [hc, ↓reduceIte]; exact qB 0
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
    exact qB _

private lemma zq (f : List Nat → RatQ) {k : Nat} {l : List Nat} (hk : k + 1 < l.length) :
    ratEq (evalAlt f (swapAdj k l)) (-(evalAlt f l)) := by
  unfold evalAlt
  rw [sortWithSign_swapAdj k l hk]
  cases ql l with
  | none => rfl
  | some pair =>
    rcases pair with ⟨s, ys⟩
    simp only [zi]
    exact zg (RatQ.ofInt s) (f ys)

private lemma evalAlt_cons_swap (f : List Nat → RatQ) (x y : Nat) (xs : List Nat) :
    ratEq (evalAlt f (x :: y :: xs)) (-(evalAlt f (y :: x :: xs))) :=
  zq f (k := 0) (l := y :: x :: xs) (by simp)

-- Bridge to ceRaw and Chevalley-Eilenberg d^{q+1} o d^q = 0

private lemma ratEq_zero_of_eq_neg {x : RatQ} (h : ratEq x (-x)) : ratEq x 0 := by
  have h1 : x.num * (x.den : Int) = (-x.num) * (x.den : Int) := h
  rw [Int.neg_mul] at h1
  have h2 : (x.num + x.num) * (x.den : Int) = 0 := by
    rw [Int.add_mul]
    omega
  have hx0 : x.num = 0 := by
    cases Int.mul_eq_zero.mp h2 with
    | inl h3 => omega
    | inr h4 => exact absurd h4 (zN x)
  exact (zO x).mpr hx0

private lemma sumRatQ_neg (n : Nat) (f : Nat → RatQ) :
    ratEq (sumRatQ n (fun i => -(f i))) (-(sumRatQ n f)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRatQ]
    have hneg : ratEq (-(sumRatQ k f + f k)) (-sumRatQ k f + -f k) := by
      have h1 := sumRatQ_sub (k + 1) (fun _ => 0) f
      have h0 : ratEq (sumRatQ (k + 1) (fun _ => 0)) 0 := qa (k + 1)
      have hl : ratEq (sumRatQ (k + 1) (fun i => (0 : RatQ) - f i)) (sumRatQ (k + 1) (fun i => -(f i))) :=
        qD (fun i _ => zk (f i))
      have hr : ratEq (sumRatQ (k + 1) (fun _ => 0) - sumRatQ (k + 1) f) (-(sumRatQ (k + 1) f)) :=
        qA (qW h0 (qB _)) (zk _)
      have heq := qA (qF hl) (qA h1 hr)
      simp only [sumRatQ] at heq
      exact qF (qA (qC (qF ih) (qB _)) heq)
    exact qA (qC ih (qB _)) (qF hneg)

private lemma sumPairs_congr {len : Nat} {f g : Nat → Nat → RatQ}
    (h : ∀ a b, a < b → b < len → ratEq (f a b) (g a b)) :
    ratEq (sumPairs len f) (sumPairs len g) := by
  unfold sumPairs
  apply qD
  intro b hb
  apply qD
  intro a ha
  exact h a b ha hb

private lemma sumPairs_eq_full (len : Nat) (f : Nat → Nat → RatQ) :
    ratEq (sumPairs len f) (sumRatQ len (fun b => sumRatQ len (fun a => if a < b then f a b else 0))) := by
  unfold sumPairs
  apply qD
  intro b hb
  refine qF (qA (qo (Nat.le_of_lt hb) _ (fun a ha _ => by
    have hnot : ¬ (a < b) := by omega
    simp [hnot, qB])) ?_)
  exact qD (fun a ha => by simp [ha, qB])

private lemma sumPairs_add (len : Nat) (f g : Nat → Nat → RatQ) :
    ratEq (sumPairs len (fun a b => f a b + g a b)) (sumPairs len f + sumPairs len g) := by
  unfold sumPairs
  exact qA (qD (fun b _ => qg b _ _)) (qg len _ _)

private lemma sumPairs_comm_sumRatQ (len m : Nat) (f : Nat → Nat → Nat → RatQ) :
    ratEq (sumPairs len (fun a b => sumRatQ m (fun t => f a b t)))
          (sumRatQ m (fun t => sumPairs len (fun a b => f a b t))) := by
  unfold sumPairs
  refine qA (qD (fun b _ => zA b m (fun a t => f a b t))) ?_
  exact zA len m _

private lemma swapAdj_length (k : Nat) (l : List Nat) : (swapAdj k l).length = l.length := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases xs with
    | nil => cases k <;> rfl
    | cons y ys =>
      cases k with
      | zero => rfl
      | succ k' => simp only [swapAdj, List.length_cons, ih]

private lemma swapAdj_getD (k : Nat) (l : List Nat) (hk : k + 1 < l.length) (d i : Nat) :
    (swapAdj k l).getD i d = l.getD (swapIdx k (k + 1) i) d := by
  induction l generalizing k i with
  | nil => simp at hk
  | cons x xs ih =>
    cases xs with
    | nil => simp at hk
    | cons y ys =>
      cases k with
      | zero =>
        cases i with
        | zero => rfl
        | succ i' =>
          cases i' with
          | zero => rfl
          | succ i'' =>
            have hne1 : (i'' + 2 == 0) = false := beq_false_of_ne (by omega)
            have hne2 : (i'' + 2 == 1) = false := beq_false_of_ne (by omega)
            simp [swapAdj, swapIdx, hne1, hne2]
      | succ k' =>
        cases i with
        | zero =>
          have hne1 : (0 == k' + 1) = false := beq_false_of_ne (by omega)
          have hne2 : (0 == k' + 2) = false := beq_false_of_ne (by omega)
          simp [swapAdj, swapIdx, hne1, hne2]
        | succ i' =>
          have hlen : k' + 1 < (y :: ys).length := by simp only [List.length_cons] at hk ⊢; omega
          have hih := ih k' hlen i'
          have hsw : swapIdx (k' + 1) (k' + 2) (i' + 1) = swapIdx k' (k' + 1) i' + 1 := by
            unfold swapIdx
            by_cases h1 : i' = k'
            · subst h1; simp
            · by_cases h2 : i' = k' + 1
              · subst h2; simp [beq_false_of_ne h1, beq_false_of_ne (by omega : k' + 2 ≠ k' + 1)]
              · simp [beq_false_of_ne h1, beq_false_of_ne h2,
                  beq_false_of_ne (by omega : i' + 1 ≠ k' + 1), beq_false_of_ne (by omega : i' + 1 ≠ k' + 2)]
          simp only [swapAdj, List.getD, List.getElem?_cons_succ] at hih ⊢
          rw [hsw]; exact hih

private lemma zb (k j : Nat) (l : List Nat) (hk : k + 1 < l.length) :
    eraseAt j (swapAdj k l) =
      if j == k then eraseAt (k + 1) l
      else if j == k + 1 then eraseAt k l
      else if j < k then swapAdj (k - 1) (eraseAt j l)
      else swapAdj k (eraseAt j l) := by
  induction l generalizing k j with
  | nil => simp at hk
  | cons x xs ih =>
    cases xs with
    | nil => simp at hk
    | cons y ys =>
      cases k with
      | zero =>
        cases j with
        | zero => simp [swapAdj, eraseAt]
        | succ j' =>
          cases j' with
          | zero => simp [swapAdj, eraseAt]
          | succ j'' =>
            have hne1 : (j'' + 2 == 0) = false := beq_false_of_ne (by omega)
            have hne2 : (j'' + 2 == 1) = false := beq_false_of_ne (by omega)
            simp [swapAdj, eraseAt, hne1, hne2]
      | succ k' =>
        cases j with
        | zero =>
          have hne1 : (0 == k' + 1) = false := beq_false_of_ne (by omega)
          have hne2 : (0 == k' + 2) = false := beq_false_of_ne (by omega)
          simp [swapAdj, eraseAt, hne1, hne2]
        | succ j' =>
          have hlen : k' + 1 < (y :: ys).length := by simp only [List.length_cons] at hk ⊢; omega
          have hih := ih k' j' hlen
          simp only [swapAdj, eraseAt]
          rw [hih]
          by_cases h1 : j' = k'
          · subst h1; simp [eraseAt]
          · by_cases h2 : j' = k' + 1
            · subst h2; simp [beq_false_of_ne h1, beq_false_of_ne (by omega : k' + 2 ≠ k' + 1)]
            · by_cases hlt : j' < k'
              · have hlt' : j' + 1 < k' + 1 := Nat.succ_lt_succ hlt
                have hsub : k' + 1 - 1 = (k' - 1) + 1 := by omega
                simp only [beq_false_of_ne h1, beq_false_of_ne h2,
                  beq_false_of_ne (by omega : j' + 1 ≠ k' + 1), beq_false_of_ne (by omega : j' + 1 ≠ k' + 2),
                  Bool.false_eq_true, ↓reduceIte, hlt, hlt', hsub]
                exact (zX (k' - 1) x (eraseAt j' (y :: ys))).symm
              · have hlt' : ¬ (j' + 1 < k' + 1) := by omega
                simp only [beq_false_of_ne h1, beq_false_of_ne h2,
                  beq_false_of_ne (by omega : j' + 1 ≠ k' + 1), beq_false_of_ne (by omega : j' + 1 ≠ k' + 2),
                  Bool.false_eq_true, ↓reduceIte, hlt, hlt']
                exact (zX k' x (eraseAt j' (y :: ys))).symm

private def ceRaw (n : Nat) (c : Nat → Nat → Nat → RatQ) (f : List Nat → RatQ) (L : List Nat) : RatQ :=
  sumPairs L.length (fun a b =>
    let sgnAB : Int := if (a + b) % 2 == 0 then 1 else -1
    sumRatQ n (fun m =>
      RatQ.ofInt sgnAB * c (L.getD a 0) (L.getD b 0) m * evalAlt f (m :: eraseTwo L a b)))

private lemma ceEntry_eq_ceRaw {n : Nat} {c : Nat → Nat → Nat → RatQ} {I J : List Nat}
    (hincI : qT I) :
    ratEq (ceEntry n c I J) (ceRaw n c (fun L => if L == J then 1 else 0) I) := by
  unfold ceEntry ceRaw
  apply sumPairs_congr
  intro a b hab hb
  apply qD
  intro m _
  have hinc_rest : qT (eraseTwo I a b) := eraseTwo_isStrictInc hab hincI
  have hev := evalAlt_cons_inc (fun L => if L == J then (1 : RatQ) else 0) hinc_rest m
  unfold insertSign
  by_cases hc : (eraseTwo I a b).contains m = true
  · simp only [hc, ↓reduceIte] at hev ⊢
    have h0l : ratEq (RatQ.ofInt ((if (a + b) % 2 == 0 then 1 else -1) * 0) * c (I.getD a 0) (I.getD b 0) m) 0 := by
      rw [Int.mul_zero]; exact qL _
    have h0r : ratEq (RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m *
        evalAlt (fun L => if L == J then 1 else 0) (m :: eraseTwo I a b)) 0 :=
      qA (qE (qB _) hev) (qI _)
    exact qA h0l (qF h0r)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hev ⊢
    change ratEq (RatQ.ofInt ((if (a + b) % 2 == 0 then 1 else -1) *
        (if qh (eraseTwo I a b) m == J then insParity (eraseTwo I a b) m else 0)) *
        c (I.getD a 0) (I.getD b 0) m)
      (RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m *
        evalAlt (fun L => if L == J then 1 else 0) (m :: eraseTwo I a b))
    refine qA ?_ (qE (qB _) (qF hev))
    by_cases hmatch : (qh (eraseTwo I a b) m == J) = true
    · simp only [hmatch, ↓reduceIte]
      refine qA (qE (qF (qZ _ _)) (qB _)) ?_
      refine qA (qM _ _ _) ?_
      refine qA (qE (qB _) (qU _ _)) ?_
      refine qA (qF (qM _ _ _)) ?_
      exact qE (qB _) (qF (qc _))
    · simp only [hmatch, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
      exact qA (qL _) (qF (qA (qE (qB _) (qI _)) (qI _)))

private lemma matMul_ceMatrix_eq_ceRaw {n q : Nat} {c : Nat → Nat → Nat → RatQ}
    {rIdx cIdx : Nat} (hr : rIdx < binom n (q + 2)) (_hc : cIdx < binom n q) :
    ratEq (matMulQ (binom n (q + 1)) (ceMatrix n c (q + 1)) (ceMatrix n c q) rIdx cIdx)
      (ceRaw n c (ceRaw n c (fun L => if L == (incTuples n q).getD cIdx [] then 1 else 0))
        ((incTuples n (q + 2)).getD rIdx [])) := by
  let I := (incTuples n (q + 2)).getD rIdx []
  let K := (incTuples n q).getD cIdx []
  have hr' : rIdx < (incTuples n (q + 2)).length := by rw [zj]; exact hr
  rcases zT n (q + 2) I (qq _ [] rIdx hr') with ⟨hIlen, hIinc, hIlt⟩
  simp only [matMulQ, ceMatrix]
  change ratEq (sumRatQ (binom n (q + 1)) (fun t =>
      ceEntry n c I ((incTuples n (q + 1)).getD t []) *
      ceEntry n c ((incTuples n (q + 1)).getD t []) K))
    (ceRaw n c (ceRaw n c (fun L => if L == K then 1 else 0)) I)
  have hrep : ratEq (sumRatQ (binom n (q + 1)) (fun t =>
      ceEntry n c I ((incTuples n (q + 1)).getD t []) *
      ceEntry n c ((incTuples n (q + 1)).getD t []) K))
    (sumRatQ (binom n (q + 1)) (fun t =>
      ceRaw n c (fun L => if L == (incTuples n (q + 1)).getD t [] then 1 else 0) I *
      ceRaw n c (fun L => if L == K then 1 else 0) ((incTuples n (q + 1)).getD t []))) := by
    apply qD
    intro t ht
    have ht' : t < (incTuples n (q + 1)).length := by rw [zj]; exact ht
    have hJinc := (zT n (q + 1) _ (qq _ [] t ht')).2.1
    exact qE (ceEntry_eq_ceRaw hIinc) (ceEntry_eq_ceRaw hJinc)
  refine qA hrep ?_
  unfold ceRaw
  have hswap1 : ratEq (sumRatQ (binom n (q + 1)) (fun t =>
      sumPairs I.length (fun a b =>
        sumRatQ n (fun m =>
          RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m *
          evalAlt (fun L => if L == (incTuples n (q + 1)).getD t [] then 1 else 0) (m :: eraseTwo I a b))) *
      ceRaw n c (fun L => if L == K then 1 else 0) ((incTuples n (q + 1)).getD t [])))
    (sumPairs I.length (fun a b =>
      sumRatQ n (fun m =>
        RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m *
        sumRatQ (binom n (q + 1)) (fun t =>
          evalAlt (fun L => if L == (incTuples n (q + 1)).getD t [] then 1 else 0) (m :: eraseTwo I a b) *
          ceRaw n c (fun L => if L == K then 1 else 0) ((incTuples n (q + 1)).getD t []))))) := by
    have hA : ratEq (sumRatQ (binom n (q + 1)) (fun t =>
        sumPairs I.length (fun a b =>
          sumRatQ n (fun m =>
            RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m *
            evalAlt (fun L => if L == (incTuples n (q + 1)).getD t [] then 1 else 0) (m :: eraseTwo I a b))) *
        ceRaw n c (fun L => if L == K then 1 else 0) ((incTuples n (q + 1)).getD t [])))
      (sumRatQ (binom n (q + 1)) (fun t =>
        sumPairs I.length (fun a b =>
          sumRatQ n (fun m =>
            (RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m) *
            (evalAlt (fun L => if L == (incTuples n (q + 1)).getD t [] then 1 else 0) (m :: eraseTwo I a b) *
             ceRaw n c (fun L => if L == K then 1 else 0) ((incTuples n (q + 1)).getD t [])))))) := by
      apply qD
      intro t _
      unfold sumPairs
      refine qA (zY I.length _ _) (qD (fun b _ => ?_))
      refine qA (zY b _ _) (qD (fun a _ => ?_))
      refine qA (zY n _ _) (qD (fun m _ => ?_))
      exact qM _ _ _
    refine qA hA ?_
    refine qA (qF (sumPairs_comm_sumRatQ I.length (binom n (q + 1)) _)) ?_
    apply sumPairs_congr
    intro a b _ _
    refine qA (zA (binom n (q + 1)) n _) ?_
    apply qD
    intro m _
    exact qF (qn (binom n (q + 1)) _ _)
  refine qA hswap1 ?_
  apply sumPairs_congr
  intro a b hab hb
  apply qD
  intro m hm
  apply qE (qB _)
  have hrest_inc : qT (eraseTwo I a b) := eraseTwo_isStrictInc hab hIinc
  have hrest_len : (eraseTwo I a b).length = q := by rw [eraseTwo_length hab hb, hIlen]; omega
  have hev_rhs := evalAlt_cons_inc (ceRaw n c (fun L => if L == K then 1 else 0)) hrest_inc m
  refine qA ?_ (qF hev_rhs)
  by_cases hcont : (eraseTwo I a b).contains m = true
  · simp only [hcont, ↓reduceIte]
    refine qA (qD (g := fun _ => 0) (fun t _ => ?_)) (qa _)
    have hev_t := evalAlt_cons_inc (fun L => if L == (incTuples n (q + 1)).getD t [] then (1 : RatQ) else 0) hrest_inc m
    simp only [hcont, ↓reduceIte] at hev_t
    exact qA (qE hev_t (qB _)) (qL _)
  · simp only [hcont, Bool.false_eq_true, ↓reduceIte]
    have hnot : (eraseTwo I a b).contains m = false := by cases h : (eraseTwo I a b).contains m <;> simp_all
    let J₀ := qh (eraseTwo I a b) m
    have hJ₀_len : J₀.length = q + 1 := by rw [insSorted_length hrest_inc hnot, hrest_len]
    have hJ₀_inc : qT J₀ := insSorted_isStrictInc hrest_inc
    have hJ₀_lt : ∀ x, x ∈ J₀ → x < n := fun x hx => by
      cases insSorted_mem hx with
      | inl hx_eq => subst hx_eq; exact hm
      | inr hmem => exact hIlt x (eraseTwo_mem hab hmem)
    have hJ₀_mem : J₀ ∈ incTuples n (q + 1) := incTuples_complete n (q + 1) J₀ hJ₀_len hJ₀_inc hJ₀_lt
    rcases list_exists_getD_of_mem [] (incTuples n (q + 1)) J₀ hJ₀_mem with ⟨t₀, ht₀, ht₀_eq⟩
    have ht₀_b : t₀ < binom n (q + 1) := by rw [← zj]; exact ht₀
    have hs := qX ht₀_b (fun t =>
      evalAlt (fun L => if L == (incTuples n (q + 1)).getD t [] then 1 else 0) (m :: eraseTwo I a b) *
      ceRaw n c (fun L => if L == K then 1 else 0) ((incTuples n (q + 1)).getD t [])) (by
      intro t ht hne
      have hev_t := evalAlt_cons_inc (fun L => if L == (incTuples n (q + 1)).getD t [] then (1 : RatQ) else 0) hrest_inc m
      simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hev_t
      have hJne : J₀ ≠ (incTuples n (q + 1)).getD t [] := by
        intro heq
        have ht' : t < (incTuples n (q + 1)).length := by rw [zj]; exact ht
        exact hne (incTuples_injective n (q + 1) t t₀ ht' ht₀ (heq.symm.trans ht₀_eq.symm))
      have hbeq : (J₀ == (incTuples n (q + 1)).getD t []) = false := beq_false_of_ne hJne
      change ratEq (evalAlt _ _ * _) 0
      refine qA (qE hev_t (qB _)) ?_
      simp only [J₀] at hbeq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact qA (qE (qI _) (qB _)) (qL _))
    refine qA hs ?_
    have hev_t0 := evalAlt_cons_inc (fun L => if L == (incTuples n (q + 1)).getD t₀ [] then (1 : RatQ) else 0) hrest_inc m
    simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hev_t0
    rw [ht₀_eq] at hev_t0 ⊢
    simp only [J₀, beq_self_eq_true, ↓reduceIte] at hev_t0
    exact qE (qA hev_t0 (qc _)) (qB _)

-- Alternating property of ceRaw: ceRaw (swapAdj k L) = - ceRaw L

private lemma ratEq_ofInt_neg_mul (s : Int) (x y : RatQ) :
    ratEq (RatQ.ofInt (-s) * x * y) (-(RatQ.ofInt s * x * y)) := by
  have h : RatQ.ofInt (-s) = -(RatQ.ofInt s) := rfl
  rw [h]
  exact qA (qE (zg _ _) (qB _)) (zg _ _)

private lemma ratEq_rearr5 (s1 s2 : Int) (c1 c2 ev : RatQ) :
    ratEq ((RatQ.ofInt s1 * c1) * (RatQ.ofInt s2 * c2 * ev))
          (RatQ.ofInt (s1 * s2) * (c1 * c2) * ev) := by
  refine qA (qF (qM (RatQ.ofInt s1 * c1) (RatQ.ofInt s2 * c2) ev)) ?_
  refine qE ?_ (qB ev)
  refine qA (qM (RatQ.ofInt s1) c1 (RatQ.ofInt s2 * c2)) ?_
  refine qA (qE (qB _) (qF (qM c1 (RatQ.ofInt s2) c2))) ?_
  refine qA (qE (qB _) (qE (qU c1 (RatQ.ofInt s2)) (qB c2))) ?_
  refine qA (qE (qB _) (qM (RatQ.ofInt s2) c1 c2)) ?_
  refine qA (qF (qM (RatQ.ofInt s1) (RatQ.ofInt s2) (c1 * c2))) ?_
  exact qE (qZ s1 s2) (qB (c1 * c2))

private def ceTerm (n : Nat) (c : Nat → Nat → Nat → RatQ) (f : List Nat → RatQ)
    (M : List Nat) (a b : Nat) : RatQ :=
  if a < b then
    sumRatQ n (fun m =>
      RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (M.getD a 0) (M.getD b 0) m *
      evalAlt f (m :: eraseTwo M a b))
  else 0

private lemma swapIdx_adj_lt_iff {k a b : Nat}
    (hnot1 : ¬ (a = k ∧ b = k + 1)) (hnot2 : ¬ (a = k + 1 ∧ b = k)) :
    swapIdx k (k + 1) a < swapIdx k (k + 1) b ↔ a < b := by
  unfold swapIdx
  by_cases ha1 : a = k
  · subst ha1
    by_cases hb1 : b = a
    · subst hb1; simp
    · by_cases hb2 : b = a + 1
      · exact absurd ⟨rfl, hb2⟩ hnot1
      · simp [beq_false_of_ne hb1, beq_false_of_ne hb2]; omega
  · by_cases ha2 : a = k + 1
    · subst ha2
      by_cases hb1 : b = k
      · exact absurd ⟨rfl, hb1⟩ hnot2
      · by_cases hb2 : b = k + 1
        · subst hb2; simp [beq_false_of_ne ha1]
        · simp [beq_false_of_ne ha1, beq_false_of_ne hb1, beq_false_of_ne hb2]; omega
    · by_cases hb1 : b = k
      · subst hb1; simp [beq_false_of_ne ha1, beq_false_of_ne ha2]; omega
      · by_cases hb2 : b = k + 1
        · subst hb2; simp [beq_false_of_ne ha1, beq_false_of_ne ha2, beq_false_of_ne hb1]; omega
        · simp [beq_false_of_ne ha1, beq_false_of_ne ha2, beq_false_of_ne hb1, beq_false_of_ne hb2]

private lemma ceTerm_swapAdj_cancel {n : Nat} {c : Nat → Nat → Nat → RatQ} (f : List Nat → RatQ)
    {k a b : Nat} {L : List Nat} (hk : k + 1 < L.length) (hb : b < L.length)
    (hnot1 : ¬ (a = k ∧ b = k + 1)) (hnot2 : ¬ (a = k + 1 ∧ b = k)) :
    ratEq (ceTerm n c f (swapAdj k L) (swapIdx k (k + 1) a) (swapIdx k (k + 1) b) + ceTerm n c f L a b) 0 := by
  have hsw_lt_iff : swapIdx k (k + 1) a < swapIdx k (k + 1) b ↔ a < b := swapIdx_adj_lt_iff hnot1 hnot2
  unfold ceTerm
  by_cases hab : a < b
  · have hsw_ab : swapIdx k (k + 1) a < swapIdx k (k + 1) b := hsw_lt_iff.mpr hab
    simp only [hab, hsw_ab, ↓reduceIte]
    refine qA (qF (qg n _ _)) ?_
    refine qA (qD (g := fun _ => 0) (fun m _ => ?_)) (qa n)
    have hga : (swapAdj k L).getD (swapIdx k (k + 1) a) 0 = L.getD a 0 := by
      rw [swapAdj_getD k L hk 0 (swapIdx k (k + 1) a), zD]
    have hgb : (swapAdj k L).getD (swapIdx k (k + 1) b) 0 = L.getD b 0 := by
      rw [swapAdj_getD k L hk 0 (swapIdx k (k + 1) b), zD]
    rw [hga, hgb]
    by_cases ha_in : a = k ∨ a = k + 1
    · have hb_gt : k + 1 < b := by omega
      have hsw_b : swapIdx k (k + 1) b = b := by
        unfold swapIdx; simp [beq_false_of_ne (by omega : b ≠ k), beq_false_of_ne (by omega : b ≠ k + 1)]
      have herase : eraseTwo (swapAdj k L) (swapIdx k (k + 1) a) (swapIdx k (k + 1) b) = eraseTwo L a b := by
        rw [qV hsw_ab, qV hab, hsw_b]
        rw [zb k b L hk]
        have hnbk : ¬ (b < k) := by omega
        simp only [beq_false_of_ne (by omega : b ≠ k), beq_false_of_ne (by omega : b ≠ k + 1),
          Bool.false_eq_true, ↓reduceIte, hnbk]
        have hk_eb : k + 1 < (eraseAt b L).length := by rw [zW]; simp only [hb, ↓reduceIte]; omega
        rw [zb k (swapIdx k (k + 1) a) (eraseAt b L) hk_eb]
        rcases ha_in with ha_eq | ha_eq
        · rw [ha_eq]
          have hswa : swapIdx k (k + 1) k = k + 1 := by unfold swapIdx; simp
          rw [hswa]; simp [beq_false_of_ne (by omega : k + 1 ≠ k)]
        · rw [ha_eq]
          have hswa : swapIdx k (k + 1) (k + 1) = k := by unfold swapIdx; simp [beq_false_of_ne (by omega : k + 1 ≠ k)]
          rw [hswa]; simp
      rw [herase]
      have hopp : (if (swapIdx k (k + 1) a + swapIdx k (k + 1) b) % 2 == 0 then (1 : Int) else -1) =
          -(if (a + b) % 2 == 0 then 1 else -1) := by
        rw [hsw_b]
        rcases ha_in with ha_eq | ha_eq
        · rw [ha_eq]
          have hswa : swapIdx k (k + 1) k = k + 1 := by unfold swapIdx; simp
          rw [hswa]
          by_cases hpar : (k + b) % 2 = 0
          · have h1 : (k + 1 + b) % 2 ≠ 0 := by omega
            simp [hpar, beq_false_of_ne h1]
          · have h1 : (k + 1 + b) % 2 = 0 := by omega
            simp [beq_false_of_ne hpar, h1]
        · rw [ha_eq]
          have hswa : swapIdx k (k + 1) (k + 1) = k := by unfold swapIdx; simp [beq_false_of_ne (by omega : k + 1 ≠ k)]
          rw [hswa]
          by_cases hpar : (k + 1 + b) % 2 = 0
          · have h1 : (k + b) % 2 ≠ 0 := by omega
            simp [hpar, beq_false_of_ne h1]
          · have h1 : (k + b) % 2 = 0 := by omega
            simp [beq_false_of_ne hpar, h1]
      rw [hopp]
      exact qA (qC (ratEq_ofInt_neg_mul _ _ _) (qB _))
        (qA (qe _ _) (qi _))
    · by_cases hb_in : b = k ∨ b = k + 1
      · have hsw_a : swapIdx k (k + 1) a = a := by
          unfold swapIdx; simp [beq_false_of_ne (by omega : a ≠ k), beq_false_of_ne (by omega : a ≠ k + 1)]
        have herase : eraseTwo (swapAdj k L) (swapIdx k (k + 1) a) (swapIdx k (k + 1) b) = eraseTwo L a b := by
          rw [qV hsw_ab, qV hab, hsw_a]
          rw [zb k (swapIdx k (k + 1) b) L hk]
          rcases hb_in with hb_eq | hb_eq
          · rw [hb_eq]
            have hswb : swapIdx k (k + 1) k = k + 1 := by unfold swapIdx; simp
            rw [hswb]; simp [beq_false_of_ne (by omega : k + 1 ≠ k)]
          · rw [hb_eq]
            have hswb : swapIdx k (k + 1) (k + 1) = k := by unfold swapIdx; simp [beq_false_of_ne (by omega : k + 1 ≠ k)]
            rw [hswb]; simp
        rw [herase]
        have hopp : (if (swapIdx k (k + 1) a + swapIdx k (k + 1) b) % 2 == 0 then (1 : Int) else -1) =
            -(if (a + b) % 2 == 0 then 1 else -1) := by
          rw [hsw_a]
          rcases hb_in with hb_eq | hb_eq
          · rw [hb_eq]
            have hswb : swapIdx k (k + 1) k = k + 1 := by unfold swapIdx; simp
            rw [hswb]
            by_cases hpar : (a + k) % 2 = 0
            · have h1 : (a + (k + 1)) % 2 ≠ 0 := by omega
              simp [hpar, beq_false_of_ne h1]
            · have h1 : (a + (k + 1)) % 2 = 0 := by omega
              simp [beq_false_of_ne hpar, h1]
          · rw [hb_eq]
            have hswb : swapIdx k (k + 1) (k + 1) = k := by unfold swapIdx; simp [beq_false_of_ne (by omega : k + 1 ≠ k)]
            rw [hswb]
            by_cases hpar : (a + (k + 1)) % 2 = 0
            · have h1 : (a + k) % 2 ≠ 0 := by omega
              simp [hpar, beq_false_of_ne h1]
            · have h1 : (a + k) % 2 = 0 := by omega
              simp [beq_false_of_ne hpar, h1]
        rw [hopp]
        exact qA (qC (ratEq_ofInt_neg_mul _ _ _) (qB _))
          (qA (qe _ _) (qi _))
      · have hsw_a : swapIdx k (k + 1) a = a := by
          unfold swapIdx; simp [beq_false_of_ne (by omega : a ≠ k), beq_false_of_ne (by omega : a ≠ k + 1)]
        have hsw_b : swapIdx k (k + 1) b = b := by
          unfold swapIdx; simp [beq_false_of_ne (by omega : b ≠ k), beq_false_of_ne (by omega : b ≠ k + 1)]
        rw [hsw_a, hsw_b]
        have hev_neg : ratEq (evalAlt f (m :: eraseTwo (swapAdj k L) a b))
            (-(evalAlt f (m :: eraseTwo L a b))) := by
          rw [qV hab, qV hab]
          rw [zb k b L hk]
          simp only [beq_false_of_ne (by omega : b ≠ k), beq_false_of_ne (by omega : b ≠ k + 1),
            Bool.false_eq_true, ↓reduceIte]
          by_cases hbk : b < k
          · have hak : a < k - 1 := by omega
            have hk1_len : (k - 1) + 1 < (eraseAt b L).length := by rw [zW]; simp only [hb, ↓reduceIte]; omega
            simp only [hbk, ↓reduceIte]
            rw [zb (k - 1) a (eraseAt b L) hk1_len]
            simp only [beq_false_of_ne (by omega : a ≠ k - 1), beq_false_of_ne (by omega : a ≠ k - 1 + 1),
              Bool.false_eq_true, ↓reduceIte, hak]
            rw [← zX (k - 1 - 1) m (eraseAt a (eraseAt b L))]
            have hlen2 : (k - 1 - 1 + 1) + 1 < (m :: eraseAt a (eraseAt b L)).length := by
              simp only [List.length_cons, zW, hb, ↓reduceIte]
              have ha_lt' : a < L.length - 1 := by omega
              simp only [ha_lt', ↓reduceIte]; omega
            exact zq f (k := k - 1 - 1 + 1) (l := m :: eraseAt a (eraseAt b L)) hlen2
          · have hk_len : k + 1 < (eraseAt b L).length := by rw [zW]; simp only [hb, ↓reduceIte]; omega
            simp only [hbk, ↓reduceIte]
            rw [zb k a (eraseAt b L) hk_len]
            simp only [beq_false_of_ne (by omega : a ≠ k), beq_false_of_ne (by omega : a ≠ k + 1),
              Bool.false_eq_true, ↓reduceIte]
            by_cases hak : a < k
            · simp only [hak, ↓reduceIte]
              rw [← zX (k - 1) m (eraseAt a (eraseAt b L))]
              have hlen2 : (k - 1 + 1) + 1 < (m :: eraseAt a (eraseAt b L)).length := by
                simp only [List.length_cons, zW, hb, ↓reduceIte]
                have ha_lt' : a < L.length - 1 := by omega
                simp only [ha_lt', ↓reduceIte]; omega
              exact zq f (k := k - 1 + 1) (l := m :: eraseAt a (eraseAt b L)) hlen2
            · simp only [hak, ↓reduceIte]
              rw [← zX k m (eraseAt a (eraseAt b L))]
              have hlen2 : (k + 1) + 1 < (m :: eraseAt a (eraseAt b L)).length := by
                simp only [List.length_cons, zW, hb, ↓reduceIte]
                have ha_lt' : a < L.length - 1 := by omega
                simp only [ha_lt', ↓reduceIte]; omega
              exact zq f (k := k + 1) (l := m :: eraseAt a (eraseAt b L)) hlen2
        let fac := RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (L.getD a 0) (L.getD b 0) m
        have hneg := qA (qE (qB fac) hev_neg) (ratEq_mul_neg fac _)
        exact qA (qC hneg (qB _))
          (qA (qe _ _) (qi _))
  · have hsw_not : ¬ (swapIdx k (k + 1) a < swapIdx k (k + 1) b) := fun h => hab (hsw_lt_iff.mp h)
    simp only [hab, hsw_not, ↓reduceIte]
    exact qJ 0

private lemma ceRaw_swapAdj {p n : Nat} {c : Nat → Nat → Nat → RatQ}
    (hLie : IsLieAlgFamily p n c) (f : List Nat → RatQ)
    {k : Nat} {L : List Nat} (hk : k + 1 < L.length) (hLlt : ∀ x, x ∈ L → x < n) :
    ratEq (ceRaw n c f (swapAdj k L)) (-(ceRaw n c f L)) := by
  let len := L.length
  have hlen_sw : (swapAdj k L).length = len := swapAdj_length k L
  have hk_lt : k < len := by omega
  have hk1_lt : k + 1 < len := hk
  let T := ceTerm n c f
  have hLHS : ratEq (ceRaw n c f (swapAdj k L))
      (sumRatQ len (fun b => sumRatQ len (fun a => T (swapAdj k L) a b))) := by
    unfold ceRaw T ceTerm; rw [hlen_sw]; exact sumPairs_eq_full len _
  have hRHS : ratEq (ceRaw n c f L)
      (sumRatQ len (fun b => sumRatQ len (fun a => T L a b))) := by
    unfold ceRaw T ceTerm; exact sumPairs_eq_full len _
  let sw := swapIdx k (k + 1)
  have hsw_LHS : ratEq (sumRatQ len (fun b => sumRatQ len (fun a => T (swapAdj k L) a b)))
      (sumRatQ len (fun b => sumRatQ len (fun a => T (swapAdj k L) (sw a) (sw b)))) := by
    refine qA (qF (sumRatQ_swap hk_lt hk1_lt (fun b => sumRatQ len (fun a => T (swapAdj k L) a b)))) ?_
    apply qD
    intro b _
    exact qF (sumRatQ_swap hk_lt hk1_lt (fun a => T (swapAdj k L) a (sw b)))
  have hsum_zero : ratEq (sumRatQ len (fun b => sumRatQ len (fun a => T (swapAdj k L) (sw a) (sw b) + T L a b))) 0 := by
    let D : Nat → Nat → RatQ := fun a b => T (swapAdj k L) (sw a) (sw b) + T L a b
    have hD_zero : ∀ a b, b < len → ¬ (a = k ∧ b = k + 1) → ¬ (a = k + 1 ∧ b = k) →
        ratEq (D a b) 0 := fun a b hb hnot1 hnot2 => ceTerm_swapAdj_cancel f hk hb hnot1 hnot2
    have hrow_zero : ∀ b, b < len → b ≠ k → b ≠ k + 1 → ratEq (sumRatQ len (fun a => D a b)) 0 := by
      intro b hb hbk hbk1
      refine qA (qD (g := fun _ => 0) (fun a _ =>
        hD_zero a b hb (fun h => hbk1 h.2) (fun h => hbk h.2))) (qa len)
    have hrow_k : ratEq (sumRatQ len (fun a => D a k)) (D (k + 1) k) :=
      qX hk1_lt (fun a => D a k) (fun a _ hne =>
        hD_zero a k hk_lt (fun h => by omega) (fun h => hne h.1))
    have hrow_k1 : ratEq (sumRatQ len (fun a => D a (k + 1))) (D k (k + 1)) :=
      qX hk_lt (fun a => D a (k + 1)) (fun a _ hne =>
        hD_zero a (k + 1) hk1_lt (fun h => hne h.1) (fun h => by omega))
    let g : Nat → RatQ := fun b => sumRatQ len (fun a => D a b)
    have hg_rep := sumRatQ_replace hk_lt g 0
    have hg_single : ratEq (sumRatQ len (fun b => if b == k then 0 else g b)) (g (k + 1)) := by
      have hs := qX hk1_lt (fun b => if b == k then 0 else g b) (fun b hb hne => by
        by_cases hbk : b = k
        · subst hbk; simp [qB]
        · simp only [beq_false_of_ne hbk, Bool.false_eq_true, ↓reduceIte]
          exact hrow_zero b hb hbk hne)
      simp only [beq_false_of_ne (by omega : k + 1 ≠ k), Bool.false_eq_true, ↓reduceIte] at hs
      exact hs
    have htotal : ratEq (sumRatQ len g) (D (k + 1) k + D k (k + 1)) := by
      have h1 : ratEq (sumRatQ len g + (0 - g k)) (g (k + 1)) := qA (qF hg_rep) hg_single
      have h2 := qC h1 (qB (g k))
      have h3 : ratEq ((sumRatQ len g + (0 - g k)) + g k) (sumRatQ len g) :=
        qA (qQ _ _ _)
          (qA (qC (qB _)
            (qA (qC (zk _) (qB _))
              (qA (qe _ _) (qi _))))
            (qJ _))
      exact qA (qF h3)
        (qA h2 (qA (qe _ _) (qC hrow_k hrow_k1)))
    refine qA htotal ?_
    have hswk : sw k = k + 1 := by unfold sw swapIdx; simp
    have hswk1 : sw (k + 1) = k := by unfold sw swapIdx; simp [beq_false_of_ne (by omega : k + 1 ≠ k)]
    have hD1 : ratEq (D (k + 1) k) (T (swapAdj k L) k (k + 1)) := by
      unfold D; rw [hswk, hswk1]
      have h0 : T L (k + 1) k = 0 := by unfold T ceTerm; simp only [Nat.not_lt.mpr (Nat.le_succ k), ↓reduceIte]
      rw [h0]; exact qJ _
    have hD2 : ratEq (D k (k + 1)) (T L k (k + 1)) := by
      unfold D; rw [hswk, hswk1]
      have h0 : T (swapAdj k L) (k + 1) k = 0 := by unfold T ceTerm; simp only [Nat.not_lt.mpr (Nat.le_succ k), ↓reduceIte]
      rw [h0]; exact qY _
    refine qA (qC hD1 hD2) ?_
    unfold T ceTerm
    simp only [Nat.lt_succ_self, ↓reduceIte]
    refine qA (qF (qg n _ _)) ?_
    refine qA (qD (g := fun _ => 0) (fun m hm => ?_)) (qa n)
    have herase : eraseTwo (swapAdj k L) k (k + 1) = eraseTwo L k (k + 1) := by
      rw [qV (Nat.lt_succ_self k), qV (Nat.lt_succ_self k)]
      rw [zb k (k + 1) L hk]
      simp only [beq_false_of_ne (by omega : k + 1 ≠ k), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact (zM (Nat.lt_succ_self k) L).symm
    have hg1 : (swapAdj k L).getD k 0 = L.getD (k + 1) 0 := by
      rw [swapAdj_getD k L hk 0 k]; exact congrArg (fun idx => L.getD idx 0) hswk
    have hg2 : (swapAdj k L).getD (k + 1) 0 = L.getD k 0 := by
      rw [swapAdj_getD k L hk 0 (k + 1)]; exact congrArg (fun idx => L.getD idx 0) hswk1
    rw [herase, hg1, hg2]
    have hlk_lt : L.getD k 0 < n := hLlt _ (qq L 0 k hk_lt)
    have hlk1_lt : L.getD (k + 1) 0 < n := hLlt _ (qq L 0 (k + 1) hk1_lt)
    have hskew : ratEq (c (L.getD (k + 1) 0) (L.getD k 0) m + c (L.getD k 0) (L.getD (k + 1) 0) m) 0 :=
      hLie.2.2.1 _ _ m hlk1_lt hlk_lt hm
    have hfac : ratEq
        (RatQ.ofInt (if (k + (k + 1)) % 2 == 0 then 1 else -1) * c (L.getD (k + 1) 0) (L.getD k 0) m * evalAlt f (m :: eraseTwo L k (k + 1)) +
         RatQ.ofInt (if (k + (k + 1)) % 2 == 0 then 1 else -1) * c (L.getD k 0) (L.getD (k + 1) 0) m * evalAlt f (m :: eraseTwo L k (k + 1)))
        (RatQ.ofInt (if (k + (k + 1)) % 2 == 0 then 1 else -1) *
          (c (L.getD (k + 1) 0) (L.getD k 0) m + c (L.getD k 0) (L.getD (k + 1) 0) m) *
          evalAlt f (m :: eraseTwo L k (k + 1))) := by
      refine qA (qF (qz _ _ _)) ?_
      exact qE (qF (qy _ _ _)) (qB _)
    exact qA hfac (qA (qE (qA (qE (qB _) hskew) (qI _)) (qB _)) (qL _))
  have hadd0 : ratEq (ceRaw n c f (swapAdj k L) + ceRaw n c f L) 0 := by
    refine qA (qC (qA hLHS hsw_LHS) hRHS) ?_
    refine qA (qF (qg len _ _)) ?_
    refine qA (qD (fun b _ => qF (qg len _ _))) ?_
    exact hsum_zero
  have h1 := qC hadd0 (qB (-(ceRaw n c f L)))
  have h2 : ratEq ((ceRaw n c f (swapAdj k L) + ceRaw n c f L) + -(ceRaw n c f L))
      (ceRaw n c f (swapAdj k L)) :=
    qA (qQ _ _ _)
      (qA (qC (qB _) (qi _)) (qJ _))
  exact qA (qF h2) (qA h1 (qY _))

private lemma swapAdj_append_left (pre post : List Nat) (k : Nat) :
    swapAdj (pre.length + k) (pre ++ post) = pre ++ swapAdj k post := by
  induction pre with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.cons_append]
    have hadd : (xs.length + 1) + k = (xs.length + k) + 1 := by omega
    rw [hadd, zX, ih]

private lemma isStrictInc_append_left {pre post : List Nat} (h : qT (pre ++ post)) :
    qT pre := by
  induction pre with
  | nil => trivial
  | cons a as ih =>
    simp only [List.cons_append] at h
    rw [zE]
    exact ⟨fun y hy => qr h y (List.mem_append.mpr (Or.inl hy)), ih (qu h)⟩

private lemma isStrictInc_append_right {pre post : List Nat} (h : qT (pre ++ post)) :
    qT post := by
  induction pre with
  | nil => exact h
  | cons _ _ ih => exact ih (qu h)

private lemma ceRaw_evalAlt_aux {p n : Nat} {c : Nat → Nat → Nat → RatQ}
    (hLie : IsLieAlgFamily p n c) (f : List Nat → RatQ) (m : Nat) (hm : m < n) :
    ∀ (rest pre : List Nat),
      qT (pre ++ rest) →
      (∀ z, z ∈ pre → z < m) →
      (∀ z, z ∈ pre → z < n) →
      (∀ z, z ∈ rest → z < n) →
      ratEq (evalAlt (ceRaw n c f) (pre ++ m :: rest)) (ceRaw n c f (pre ++ m :: rest)) := by
  intro rest
  induction rest with
  | nil =>
    intro pre hinc hlt_m _ _
    have hinc_all : qT (pre ++ [m]) := by
      rw [List.append_nil] at hinc
      exact isStrictInc_append_singleton hinc hlt_m
    exact evalAlt_of_inc (ceRaw n c f) hinc_all
  | cons x xs ih =>
    intro pre hinc hlt_m hpre_lt hrest_lt
    by_cases hmx : m < x
    · have hinc_r : qT (x :: xs) := isStrictInc_append_right hinc
      have hinc_all : qT (pre ++ m :: x :: xs) := by
        apply isStrictInc_append (isStrictInc_append_left hinc)
        · rw [zE]
          refine ⟨fun y hy => ?_, hinc_r⟩
          cases hy with
          | head => exact hmx
          | tail _ hmem => exact Nat.lt_trans hmx (qr hinc_r y hmem)
        · intro a ha b hb
          cases hb with
          | head => exact hlt_m a ha
          | tail _ hmem =>
            cases hmem with
            | head => exact Nat.lt_trans (hlt_m a ha) hmx
            | tail _ hmem2 => exact Nat.lt_trans (hlt_m a ha) (Nat.lt_trans hmx (qr hinc_r b hmem2))
      exact evalAlt_of_inc (ceRaw n c f) hinc_all
    · by_cases hmeq : m = x
      · subst hmeq
        have hsw_id : swapAdj pre.length (pre ++ m :: m :: xs) = pre ++ m :: m :: xs := by
          have h := swapAdj_append_left pre (m :: m :: xs) 0
          simp only [Nat.add_zero, swapAdj] at h; exact h
        have hlen : pre.length + 1 < (pre ++ m :: m :: xs).length := by simp
        have hev_neg := zq (ceRaw n c f) hlen
        rw [hsw_id] at hev_neg
        have hev0 : ratEq (evalAlt (ceRaw n c f) (pre ++ m :: m :: xs)) 0 := ratEq_zero_of_eq_neg hev_neg
        have hall_lt : ∀ z, z ∈ pre ++ m :: m :: xs → z < n := by
          intro z hz
          cases List.mem_append.mp hz with
          | inl h1 => exact hpre_lt z h1
          | inr h2 =>
            cases h2 with
            | head => exact hm
            | tail _ h3 => exact hrest_lt z h3
        have hce_neg := ceRaw_swapAdj hLie f hlen hall_lt
        rw [hsw_id] at hce_neg
        have hce0 : ratEq (ceRaw n c f (pre ++ m :: m :: xs)) 0 := ratEq_zero_of_eq_neg hce_neg
        exact qA hev0 (qF hce0)
      · have hxm : x < m := by omega
        have hsw : swapAdj pre.length (pre ++ m :: x :: xs) = (pre ++ [x]) ++ m :: xs := by
          have h := swapAdj_append_left pre (m :: x :: xs) 0
          simp only [Nat.add_zero, swapAdj, List.append_assoc, List.singleton_append] at h ⊢
          exact h
        have hlen : pre.length + 1 < (pre ++ m :: x :: xs).length := by simp
        have hall_lt : ∀ z, z ∈ pre ++ m :: x :: xs → z < n := by
          intro z hz
          cases List.mem_append.mp hz with
          | inl h1 => exact hpre_lt z h1
          | inr h2 =>
            cases h2 with
            | head => exact hm
            | tail _ h3 => exact hrest_lt z h3
        have hev_sw := zq (ceRaw n c f) hlen
        have hce_sw := ceRaw_swapAdj hLie f hlen hall_lt
        rw [hsw] at hev_sw hce_sw
        have hih := ih (pre ++ [x])
          (by rw [List.append_assoc, List.singleton_append]; exact hinc)
          (fun z hz => by
            cases List.mem_append.mp hz with
            | inl h1 => exact hlt_m z h1
            | inr h2 => cases h2 with | head => exact hxm | tail _ h0 => cases h0)
          (fun z hz => by
            cases List.mem_append.mp hz with
            | inl h1 => exact hpre_lt z h1
            | inr h2 => cases h2 with | head => exact hrest_lt x (List.Mem.head _) | tail _ h0 => cases h0)
          (fun z hz => hrest_lt z (List.Mem.tail _ hz))
        have hneg_eq : ratEq (-(evalAlt (ceRaw n c f) (pre ++ m :: x :: xs)))
            (-(ceRaw n c f (pre ++ m :: x :: xs))) :=
          qA (qF hev_sw) (qA hih hce_sw)
        exact qA (qF (ratEq_neg_neg _))
          (qA (ratEq_neg_congr hneg_eq) (ratEq_neg_neg _))

private lemma ceRaw_evalAlt_eq {p n : Nat} {c : Nat → Nat → Nat → RatQ}
    (hLie : IsLieAlgFamily p n c) (f : List Nat → RatQ)
    {rest : List Nat} (hinc : qT rest) (hrest_lt : ∀ z, z ∈ rest → z < n)
    {m : Nat} (hm : m < n) :
    ratEq (evalAlt (ceRaw n c f) (m :: rest)) (ceRaw n c f (m :: rest)) :=
  ceRaw_evalAlt_aux hLie f m hm rest [] hinc (fun _ h => by cases h) (fun _ h => by cases h) hrest_lt

-- Part A (Jacobi triples) and Part B (disjoint pairs) for d^{q+1} o d^q = 0

private lemma sumPairs_succ_split (k : Nat) (G : Nat → Nat → RatQ) :
    ratEq (sumPairs (k + 1) G)
      (sumRatQ k (fun t => G 0 (t + 1)) + sumPairs k (fun u v => G (u + 1) (v + 1))) := by
  induction k with
  | zero =>
    unfold sumPairs
    simp only [sumRatQ]
    exact qF (qJ 0)
  | succ m ih =>
    unfold sumPairs at ih ⊢
    simp only [sumRatQ]
    have hshift := sumRatQ_shift m (fun a => G a (m + 1))
    refine qA (qC ih hshift) ?_
    refine qA (qQ _ _ _) ?_
    refine qA (qC (qB _) (qF (qQ _ _ _))) ?_
    refine qA (qC (qB _) (qC (qe _ _) (qB _))) ?_
    refine qA (qC (qB _) (qQ _ _ _)) ?_
    exact qF (qQ _ _ _)

private lemma sumRatQ_eraseAt_reindex {len k : Nat} (hk : k < len) (g : Nat → RatQ) :
    ratEq (sumRatQ (len - 1) (fun t => g (if t < k then t else t + 1)))
          (sumRatQ len (fun i => if i == k then 0 else g i)) := by
  induction len generalizing k with
  | zero => omega
  | succ m ih =>
    simp only [Nat.add_sub_cancel]
    by_cases hkm : k = m
    · subst hkm
      simp only [sumRatQ, beq_self_eq_true, ↓reduceIte]
      refine qA ?_ (qF (qJ _))
      apply qD
      intro t ht
      have hne : (t == k) = false := beq_false_of_ne (by omega)
      simp [ht, hne, qB]
    · have hk' : k < m := by omega
      cases m with
      | zero => omega
      | succ m' =>
        simp only [sumRatQ]
        have hih := ih hk'
        simp only [Nat.add_sub_cancel] at hih
        have hnot : ¬ (m' < k) := by omega
        have hne : (m' + 1 == k) = false := beq_false_of_ne (by omega)
        simp only [hnot, hne, Bool.false_eq_true, ↓reduceIte]
        exact qC hih (qB _)

private def unpos2 (a b t : Nat) : Nat :=
  let u := if t < a then t else t + 1
  if u < b then u else u + 1

private lemma unpos2_spec {a b t : Nat} (hab : a < b) :
    (unpos2 a b t = if t < a then t else if t + 1 < b then t + 1 else t + 2) ∧
    unpos2 a b t ≠ a ∧ unpos2 a b t ≠ b := by
  unfold unpos2
  by_cases h1 : t < a
  · have h2 : t < b := Nat.lt_trans h1 hab
    simp only [h1, h2, ↓reduceIte]
    exact ⟨trivial, by omega, by omega⟩
  · by_cases h2 : t + 1 < b
    · simp only [h1, h2, ↓reduceIte]
      exact ⟨trivial, by omega, by omega⟩
    · simp only [h1, h2, ↓reduceIte]
      exact ⟨trivial, by omega, by omega⟩

private lemma unpos2_mono {a b t₁ t₂ : Nat} (hab : a < b) (h : t₁ < t₂) :
    unpos2 a b t₁ < unpos2 a b t₂ := by
  rw [(unpos2_spec (t := t₁) hab).1, (unpos2_spec (t := t₂) hab).1]
  by_cases h1 : t₁ < a <;> by_cases h2 : t₁ + 1 < b <;>
  by_cases h3 : t₂ < a <;> by_cases h4 : t₂ + 1 < b <;>
  simp only [h1, h2, h3, h4, ↓reduceIte] <;> omega

private lemma eraseTwo_getD {a b t : Nat} (hab : a < b) (L : List Nat) (d : Nat) :
    (eraseTwo L a b).getD t d = L.getD (unpos2 a b t) d := by
  rw [qV hab, eraseAt_getD]
  unfold unpos2
  by_cases h1 : t < a
  · simp only [h1, ↓reduceIte]; rw [eraseAt_getD]; by_cases h2 : t < b <;> simp [h2]
  · simp only [h1, ↓reduceIte]; rw [eraseAt_getD]; by_cases h2 : t + 1 < b <;> simp [h2]

private lemma zu {len a b : Nat} (hab : a < b) (hb : b < len) (g : Nat → RatQ) :
    ratEq (sumRatQ (len - 2) (fun t => g (unpos2 a b t)))
          (sumRatQ len (fun i => if i == a || i == b then 0 else g i)) := by
  have h1 := sumRatQ_eraseAt_reindex (len := len - 1) (k := a) (by omega) (fun u => g (if u < b then u else u + 1))
  have hsub : len - 1 - 1 = len - 2 := by omega
  rw [hsub] at h1
  have h2 := sumRatQ_eraseAt_reindex (len := len) (k := b) hb (fun i => if i == a then 0 else g i)
  refine qA h1 ?_
  have hmid : ratEq (sumRatQ (len - 1) (fun u => if u == a then 0 else g (if u < b then u else u + 1)))
      (sumRatQ (len - 1) (fun u => if (if u < b then u else u + 1) == a then 0 else g (if u < b then u else u + 1))) := by
    apply qD
    intro u _
    by_cases hub : u < b
    · simp [hub, qB]
    · have hne1 : (u == a) = false := beq_false_of_ne (by omega)
      have hne2 : (u + 1 == a) = false := beq_false_of_ne (by omega)
      simp [hub, hne1, hne2, qB]
  refine qA hmid (qA h2 ?_)
  apply qD
  intro i _
  by_cases hia : i = a
  · subst hia; simp [beq_false_of_ne (by omega : i ≠ b), qB]
  · by_cases hib : i = b
    · subst hib; simp [beq_false_of_ne hia, qB]
    · simp [beq_false_of_ne hia, beq_false_of_ne hib, qB]

private def pos2 (a b k : Nat) : Nat :=
  k - (if a < k then 1 else 0) - (if b < k then 1 else 0)

private lemma unpos2_pos2 {a b k : Nat} (hab : a < b) (hka : k ≠ a) (hkb : k ≠ b) :
    unpos2 a b (pos2 a b k) = k := by
  rw [(unpos2_spec hab).1]
  unfold pos2
  by_cases h1 : k < a
  · have ha : ¬ (a < k) := by omega
    have hb : ¬ (b < k) := by omega
    simp only [ha, hb, ↓reduceIte, Nat.sub_zero, h1]
  · by_cases h2 : k < b
    · have ha : a < k := by omega
      have hb : ¬ (b < k) := by omega
      have h3 : ¬ (k - 1 < a) := by omega
      have h4 : k - 1 + 1 < b := by omega
      simp only [ha, hb, ↓reduceIte, Nat.sub_zero, h3, h4]
      omega
    · have ha : a < k := by omega
      have hb : b < k := by omega
      have h3 : ¬ (k - 1 - 1 < a) := by omega
      have h4 : ¬ (k - 1 - 1 + 1 < b) := by omega
      simp only [ha, hb, ↓reduceIte, h3, h4]
      omega

private lemma pos2_unpos2 {a b t : Nat} (hab : a < b) :
    pos2 a b (unpos2 a b t) = t := by
  rw [(unpos2_spec hab).1]
  unfold pos2
  by_cases h1 : t < a
  · simp only [h1, ↓reduceIte]
    have ha : ¬ (a < t) := by omega
    have hb : ¬ (b < t) := by omega
    simp [ha, hb]
  · by_cases h2 : t + 1 < b
    · simp only [h1, h2, ↓reduceIte]
      have ha : a < t + 1 := by omega
      have hb : ¬ (b < t + 1) := by omega
      simp [ha, hb]
    · simp only [h1, h2, ↓reduceIte]
      have ha : a < t + 2 := by omega
      have hb : b < t + 2 := by omega
      simp only [ha, hb, ↓reduceIte]; omega

private lemma pos2_lt_iff {a b c d : Nat} (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) : pos2 a b c < pos2 a b d ↔ c < d := by
  unfold pos2
  by_cases h1 : a < c <;> by_cases h2 : b < c <;>
  by_cases h3 : a < d <;> by_cases h4 : b < d <;>
  simp only [h1, h2, h3, h4, ↓reduceIte] <;> omega

private lemma zR {a b k : Nat} (hab : a < b) (hka : k ≠ a) (hkb : k ≠ b) (L : List Nat) :
    eraseAt (pos2 a b k) (eraseTwo L a b) =
      if k < a then eraseAt k (eraseAt a (eraseAt b L))
      else if k < b then eraseAt a (eraseAt k (eraseAt b L))
      else eraseAt a (eraseAt b (eraseAt k L)) := by
  rw [qV hab]
  unfold pos2
  by_cases h1 : k < a
  · have hna : ¬ (a < k) := by omega
    have hnb : ¬ (b < k) := by omega
    simp only [h1, hna, hnb, ↓reduceIte, Nat.sub_zero]
  · by_cases h2 : k < b
    · have ha : a < k := by omega
      have hnb : ¬ (b < k) := by omega
      simp only [h1, h2, ha, hnb, ↓reduceIte, Nat.sub_zero]
      exact (zM ha (eraseAt b L)).symm
    · have ha : a < k := by omega
      have hb : b < k := by omega
      simp only [h1, h2, ha, hb, ↓reduceIte]
      rw [← zM (a := a) (b := k - 1) (by omega) (eraseAt b L)]
      rw [← zM hb L]

private lemma eraseFour_symm {a b c d : Nat} (hab : a < b) (hcd : c < d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (L : List Nat) :
    eraseTwo (eraseTwo L a b) (pos2 a b c) (pos2 a b d) =
    eraseTwo (eraseTwo L c d) (pos2 c d a) (pos2 c d b) := by
  have hp1 : pos2 a b c < pos2 a b d :=
    (pos2_lt_iff hab (Ne.symm hac) (Ne.symm hbc) (Ne.symm had) (Ne.symm hbd)).mpr hcd
  have hp2 : pos2 c d a < pos2 c d b :=
    (pos2_lt_iff hcd hac had hbc hbd).mpr hab
  rw [qV hp1, qV hp2]
  rw [zR hab (Ne.symm had) (Ne.symm hbd) L,
      zR hcd hbc hbd L]
  unfold pos2
  by_cases hbc' : b < c
  · have h1 : ¬ (d < a) := by omega
    have h2 : ¬ (d < b) := by omega
    have h3 : a < c := by omega
    have h4 : ¬ (c < a) := by omega
    simp only [h1, h2, hbc', h3, h4, ↓reduceIte, Nat.sub_zero]
    rw [← zM (a := a) (b := c - 1) (by omega), ← zM (a := b) (b := c) hbc']
  · by_cases hda' : d < a
    · have h1 : ¬ (a < c) := by omega
      have h2 : ¬ (b < c) := by omega
      have h3 : c < a := by omega
      have h4 : ¬ (b < d) := by omega
      simp only [hda', h1, h2, h3, h4, ↓reduceIte, Nat.sub_zero]
      rw [← zM (a := c) (b := a - 1) (by omega), ← zM (a := d) (b := a) hda']
    · by_cases hac' : a < c
      · by_cases hbd' : b < d
        · have h1 : ¬ (d < a) := by omega
          have h2 : ¬ (d < b) := by omega
          have h3 : ¬ (c < a) := by omega
          simp only [h1, h2, hbc', hbd', hac', h3, ↓reduceIte, Nat.sub_zero]
          exact (zM hac' (eraseAt b (eraseAt d L))).symm
        · have hdb : d < b := by omega
          have h1 : ¬ (d < a) := by omega
          have h2 : ¬ (b < d) := by omega
          have h3 : ¬ (c < a) := by omega
          simp only [h1, hdb, hbc', h2, hac', h3, ↓reduceIte, Nat.sub_zero]
          exact (zM hac' (eraseAt d (eraseAt b L))).symm
      · have hca : c < a := by omega
        by_cases hbd' : b < d
        · have h1 : ¬ (d < a) := by omega
          have h2 : ¬ (d < b) := by omega
          have h3 : ¬ (a < c) := by omega
          simp only [h1, h2, h3, hbc', hca, hbd', ↓reduceIte, Nat.sub_zero]
          exact zM hca (eraseAt b (eraseAt d L))
        · have hdb : d < b := by omega
          have h1 : ¬ (d < a) := by omega
          have h2 : ¬ (a < c) := by omega
          have h3 : ¬ (b < d) := by omega
          simp only [h1, hdb, h2, hbc', hca, h3, ↓reduceIte, Nat.sub_zero]
          exact zM hca (eraseAt d (eraseAt b L))

private lemma sumRatQ_triple_group (len : Nat) (F : Nat → Nat → Nat → RatQ)
    (hF0 : ∀ a b k, (¬ (a < b) ∨ k = a ∨ k = b) → ratEq (F a b k) 0) :
    ratEq (sumRatQ len (fun b => sumRatQ len (fun a => sumRatQ len (fun k => F a b k))))
      (sumRatQ len (fun k => sumRatQ k (fun j => sumRatQ j (fun i =>
        F i j k + F j k i + F i k j)))) := by
  let F1 : Nat → Nat → Nat → RatQ := fun a b k => if a < b && b < k then F a b k else 0
  let F2 : Nat → Nat → Nat → RatQ := fun a b k => if k < a && a < b then F a b k else 0
  let F3 : Nat → Nat → Nat → RatQ := fun a b k => if a < k && k < b then F a b k else 0
  have hdecomp : ∀ a b k, ratEq (F a b k) (F1 a b k + F2 a b k + F3 a b k) := by
    intro a b k
    unfold F1 F2 F3
    by_cases h1 : a < b
    · by_cases h2 : b < k
      · have hna : ¬ (k < a) := by omega
        have hnb : ¬ (k < b) := by omega
        simp only [h1, h2, hna, hnb, decide_true, decide_false, Bool.and_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact qF (qA (qC (qJ _) (qB 0)) (qJ _))
      · by_cases h3 : k < a
        · have hna : ¬ (a < k) := by omega
          simp only [h1, h2, h3, hna, decide_true, decide_false, Bool.and_true, Bool.false_and,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact qF (qA (qC (qY _) (qB 0)) (qJ _))
        · by_cases h4 : a < k ∧ k < b
          · simp only [h1, h2, h3, h4.1, h4.2, decide_true, decide_false, Bool.and_true,
              Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact qF (qA (qC (qJ 0) (qB _)) (qY _))
          · have heq : k = a ∨ k = b := by omega
            simp only [h1, h2, h3, decide_false, Bool.and_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
            have hnot4 : (decide (a < k) && decide (k < b)) = false := by
              by_cases ha : a < k <;> by_cases hb : k < b <;> simp_all
            rw [hnot4]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact qA (hF0 a b k (Or.inr heq)) (qF (qA (qC (qJ 0) (qB 0)) (qJ 0)))
    · simp only [h1, decide_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hnot3 : (decide (a < k) && decide (k < b)) = false := by
        by_cases ha : a < k
        · have hnb : ¬ (k < b) := by omega
          simp [ha, hnb]
        · simp [ha]
      rw [hnot3]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact qA (hF0 a b k (Or.inl h1)) (qF (qA (qC (qJ 0) (qB 0)) (qJ 0)))
  have hS1 : ratEq (sumRatQ len (fun b => sumRatQ len (fun a => sumRatQ len (fun k => F1 a b k))))
      (sumRatQ len (fun k => sumRatQ k (fun j => sumRatQ j (fun i => F i j k)))) := by
    refine qA (qD (fun b _ => zA len len (fun a k => F1 a b k))) ?_
    refine qA (zA len len (fun b k => sumRatQ len (fun a => F1 a b k))) ?_
    apply qD
    intro k hk
    refine qA (qo (Nat.le_of_lt hk) _ (fun j hj _ => ?_)) ?_
    · refine qA (qD (g := fun _ => 0) (fun i _ => ?_)) (qa len)
      have hnjk : ¬ (j < k) := by omega
      unfold F1; simp [hnjk, qB]
    · apply qD
      intro j hj
      refine qA (qo (Nat.le_of_lt (Nat.lt_trans hj hk)) _ (fun i hi _ => ?_)) ?_
      · have hnij : ¬ (i < j) := by omega
        unfold F1; simp [hnij, qB]
      · apply qD
        intro i hi
        unfold F1; simp [hi, hj, qB]
  have hS2 : ratEq (sumRatQ len (fun b => sumRatQ len (fun a => sumRatQ len (fun k => F2 a b k))))
      (sumRatQ len (fun k => sumRatQ k (fun j => sumRatQ j (fun i => F j k i)))) := by
    apply qD
    intro k hk
    refine qA (qo (Nat.le_of_lt hk) _ (fun j hj _ => ?_)) ?_
    · refine qA (qD (g := fun _ => 0) (fun i _ => ?_)) (qa len)
      have hnjk : ¬ (j < k) := by omega
      unfold F2; simp [hnjk, qB]
    · apply qD
      intro j hj
      refine qA (qo (Nat.le_of_lt (Nat.lt_trans hj hk)) _ (fun i hi _ => ?_)) ?_
      · have hnij : ¬ (i < j) := by omega
        unfold F2; simp [hnij, qB]
      · apply qD
        intro i hi
        unfold F2; simp [hi, hj, qB]
  have hS3 : ratEq (sumRatQ len (fun b => sumRatQ len (fun a => sumRatQ len (fun k => F3 a b k))))
      (sumRatQ len (fun k => sumRatQ k (fun j => sumRatQ j (fun i => F i k j)))) := by
    apply qD
    intro k hk
    refine qA (zA len len (fun a j => F3 a k j)) ?_
    refine qA (qo (Nat.le_of_lt hk) _ (fun j hj _ => ?_)) ?_
    · refine qA (qD (g := fun _ => 0) (fun i _ => ?_)) (qa len)
      have hnjk : ¬ (j < k) := by omega
      unfold F3; simp [hnjk, qB]
    · apply qD
      intro j hj
      refine qA (qo (Nat.le_of_lt (Nat.lt_trans hj hk)) _ (fun i hi _ => ?_)) ?_
      · have hnij : ¬ (i < j) := by omega
        unfold F3; simp [hnij, qB]
      · apply qD
        intro i hi
        unfold F3; simp [hi, hj, qB]
  refine qA (qD (fun b _ => qD (fun a _ => qD (fun k _ => hdecomp a b k)))) ?_
  refine qA (qD (fun b _ => qD (fun a _ => qg len _ _))) ?_
  refine qA (qD (fun b _ => qg len _ _)) ?_
  refine qA (qg len _ _) ?_
  refine qA (qC
    (qA (qD (fun b _ => qD (fun a _ => qg len _ _)))
      (qA (qD (fun b _ => qg len _ _)) (qg len _ _))) (qB _)) ?_
  refine qA (qC (qC hS1 hS2) hS3) ?_
  refine qA (qC (qF (qg len _ _)) (qB _)) ?_
  refine qA (qF (qg len _ _)) ?_
  apply qD
  intro k _
  refine qA (qC (qF (qg k _ _)) (qB _)) ?_
  refine qA (qF (qg k _ _)) ?_
  apply qD
  intro j _
  refine qA (qC (qF (qg j _ _)) (qB _)) ?_
  exact qF (qg j _ _)

private def cePartA (n : Nat) (c : Nat → Nat → Nat → RatQ) (f : List Nat → RatQ)
    (I : List Nat) (a b : Nat) : RatQ :=
  sumRatQ n (fun m =>
    RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m *
    sumRatQ (I.length - 2) (fun t =>
      sumRatQ n (fun r =>
        RatQ.ofInt (if (t + 1) % 2 == 0 then 1 else -1) *
        c m ((eraseTwo I a b).getD t 0) r *
        evalAlt f (r :: eraseAt t (eraseTwo I a b)))))

private def cePartB (n : Nat) (c : Nat → Nat → Nat → RatQ) (f : List Nat → RatQ)
    (I : List Nat) (a b : Nat) : RatQ :=
  sumRatQ n (fun m =>
    RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m *
    sumPairs (I.length - 2) (fun u v =>
      sumRatQ n (fun r =>
        RatQ.ofInt (if (u + 1 + (v + 1)) % 2 == 0 then 1 else -1) *
        c ((eraseTwo I a b).getD u 0) ((eraseTwo I a b).getD v 0) r *
        evalAlt f (r :: m :: eraseTwo (eraseTwo I a b) u v))))

private lemma ceRaw_sq_partA_zero {p n : Nat} {c : Nat → Nat → Nat → RatQ}
    (hLie : IsLieAlgFamily p n c) (f : List Nat → RatQ)
    {I : List Nat} (hIlt : ∀ x, x ∈ I → x < n) :
    ratEq (sumPairs I.length (cePartA n c f I)) 0 := by
  let len := I.length
  let termA : Nat → Nat → Nat → RatQ := fun a b k =>
    if a < b && k != a && k != b then
      sumRatQ n (fun r =>
        sumRatQ n (fun m =>
          RatQ.ofInt ((if (a + b) % 2 == 0 then 1 else -1) * (if (pos2 a b k + 1) % 2 == 0 then 1 else -1)) *
          (c (I.getD a 0) (I.getD b 0) m * c m (I.getD k 0) r) *
          evalAlt f (r :: eraseAt (pos2 a b k) (eraseTwo I a b))))
    else 0
  have hA_eq : ratEq (sumPairs len (cePartA n c f I))
      (sumRatQ len (fun b => sumRatQ len (fun a => sumRatQ len (fun k => termA a b k)))) := by
    refine qA (sumPairs_eq_full len (cePartA n c f I)) ?_
    apply qD
    intro b hb
    apply qD
    intro a _
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte]
      unfold cePartA
      have h1 : ratEq (sumRatQ n (fun m =>
          RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m *
          sumRatQ (len - 2) (fun t => sumRatQ n (fun r =>
            RatQ.ofInt (if (t + 1) % 2 == 0 then 1 else -1) * c m ((eraseTwo I a b).getD t 0) r *
            evalAlt f (r :: eraseAt t (eraseTwo I a b))))))
        (sumRatQ (len - 2) (fun t =>
          sumRatQ n (fun r => sumRatQ n (fun m =>
            RatQ.ofInt ((if (a + b) % 2 == 0 then 1 else -1) * (if (t + 1) % 2 == 0 then 1 else -1)) *
            (c (I.getD a 0) (I.getD b 0) m * c m ((eraseTwo I a b).getD t 0) r) *
            evalAlt f (r :: eraseAt t (eraseTwo I a b)))))) := by
        have hp1 : ratEq (sumRatQ n (fun m =>
            RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m *
            sumRatQ (len - 2) (fun t => sumRatQ n (fun r =>
              RatQ.ofInt (if (t + 1) % 2 == 0 then 1 else -1) * c m ((eraseTwo I a b).getD t 0) r *
              evalAlt f (r :: eraseAt t (eraseTwo I a b))))))
          (sumRatQ n (fun m =>
            sumRatQ (len - 2) (fun t =>
              (RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m) *
              sumRatQ n (fun r =>
                RatQ.ofInt (if (t + 1) % 2 == 0 then 1 else -1) * c m ((eraseTwo I a b).getD t 0) r *
                evalAlt f (r :: eraseAt t (eraseTwo I a b)))))) :=
          qD (fun m _ => qn (len - 2) _ _)
        refine qA hp1 ?_
        refine qA (zA n (len - 2) _) ?_
        apply qD
        intro t _
        have hp2 : ratEq (sumRatQ n (fun m =>
            (RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m) *
            sumRatQ n (fun r =>
              RatQ.ofInt (if (t + 1) % 2 == 0 then 1 else -1) * c m ((eraseTwo I a b).getD t 0) r *
              evalAlt f (r :: eraseAt t (eraseTwo I a b)))))
          (sumRatQ n (fun m =>
            sumRatQ n (fun r =>
              (RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m) *
              (RatQ.ofInt (if (t + 1) % 2 == 0 then 1 else -1) * c m ((eraseTwo I a b).getD t 0) r *
                evalAlt f (r :: eraseAt t (eraseTwo I a b)))))) :=
          qD (fun m _ => qn n _ _)
        refine qA hp2 ?_
        refine qA (zA n n _) ?_
        apply qD
        intro r _
        apply qD
        intro m _
        exact ratEq_rearr5 _ _ _ _ _
      refine qA h1 ?_
      have hre := zu (len := len) hab hb (fun k =>
        sumRatQ n (fun r => sumRatQ n (fun m =>
          RatQ.ofInt ((if (a + b) % 2 == 0 then 1 else -1) * (if (pos2 a b k + 1) % 2 == 0 then 1 else -1)) *
          (c (I.getD a 0) (I.getD b 0) m * c m (I.getD k 0) r) *
          evalAlt f (r :: eraseAt (pos2 a b k) (eraseTwo I a b)))))
      refine qA (qD (fun t _ => ?_)) (qA hre (qD (fun k _ => ?_)))
      · rw [eraseTwo_getD hab I 0, pos2_unpos2 hab]; exact qB _
      · unfold termA
        by_cases hka : k = a
        · subst hka; simp [qB]
        · by_cases hkb : k = b
          · subst hkb; simp [qB]
          · simp [hab, beq_false_of_ne hka, beq_false_of_ne hkb, bne_iff_ne, hka, hkb, qB]
    · simp only [hab, ↓reduceIte]
      refine qF (qA (qD (g := fun _ => 0) (fun k _ => ?_)) (qa len))
      unfold termA; simp [hab, qB]
  refine qA hA_eq (qA (sumRatQ_triple_group len termA (fun a b k h => by
    unfold termA
    rcases h with h1 | rfl | rfl
    · simp [h1, qB]
    · simp [qB]
    · simp [qB])) ?_)
  refine qA (qD (g := fun _ => 0) (fun k hk => ?_)) (qa len)
  refine qA (qD (g := fun _ => 0) (fun j hj => ?_)) (qa k)
  refine qA (qD (g := fun _ => 0) (fun i hi => ?_)) (qa j)
  unfold termA
  have hij : i < j := hi
  have hjk : j < k := hj
  have hik : i < k := Nat.lt_trans hi hj
  have hki : k ≠ i := by omega
  have hkj : k ≠ j := by omega
  have hij_ne : i ≠ j := by omega
  have hik_ne : i ≠ k := by omega
  have hji : j ≠ i := by omega
  have hjk_ne : j ≠ k := by omega
  simp only [hij, hjk, hik, decide_true, bne_iff_ne.mpr hki, bne_iff_ne.mpr hkj,
    bne_iff_ne.mpr hij_ne, bne_iff_ne.mpr hik_ne, bne_iff_ne.mpr hji, bne_iff_ne.mpr hjk_ne,
    Bool.and_true, ↓reduceIte]
  have he1 : eraseAt (pos2 i j k) (eraseTwo I i j) = eraseAt i (eraseAt j (eraseAt k I)) := by
    rw [zR hij hki hkj I]
    have h1 : ¬ (k < i) := by omega
    have h2 : ¬ (k < j) := by omega
    simp [h1, h2]
  have he2 : eraseAt (pos2 j k i) (eraseTwo I j k) = eraseAt i (eraseAt j (eraseAt k I)) := by
    rw [zR hjk hij_ne hik_ne I]
    simp [hij]
  have he3 : eraseAt (pos2 i k j) (eraseTwo I i k) = eraseAt i (eraseAt j (eraseAt k I)) := by
    rw [zR hik hji hjk_ne I]
    have h1 : ¬ (j < i) := by omega
    simp [h1, hjk]
  rw [he1, he2, he3]
  let sgn0 : Int := if (i + j + k + 1) % 2 == 0 then 1 else -1
  have hs1 : (if (i + j) % 2 == 0 then (1 : Int) else -1) * (if (pos2 i j k + 1) % 2 == 0 then 1 else -1) = sgn0 := by
    unfold pos2 sgn0
    simp only [hik, hjk, ↓reduceIte]
    by_cases h1 : (i + j) % 2 = 0 <;> by_cases h2 : (k - 1 - 1 + 1) % 2 = 0
    · have h3 : (i + j + k + 1) % 2 = 0 := by omega
      simp [h1, h2, h3]
    · have h3 : (i + j + k + 1) % 2 ≠ 0 := by omega
      simp [h1, beq_false_of_ne h2, beq_false_of_ne h3]
    · have h3 : (i + j + k + 1) % 2 ≠ 0 := by omega
      simp [beq_false_of_ne h1, h2, beq_false_of_ne h3]
    · have h3 : (i + j + k + 1) % 2 = 0 := by omega
      simp [beq_false_of_ne h1, beq_false_of_ne h2, h3]
  have hs2 : (if (j + k) % 2 == 0 then (1 : Int) else -1) * (if (pos2 j k i + 1) % 2 == 0 then 1 else -1) = sgn0 := by
    unfold pos2 sgn0
    have hnj : ¬ (j < i) := by omega
    have hnk : ¬ (k < i) := by omega
    simp only [hnj, hnk, ↓reduceIte, Nat.sub_zero]
    by_cases h1 : (j + k) % 2 = 0 <;> by_cases h2 : (i + 1) % 2 = 0
    · have h3 : (i + j + k + 1) % 2 = 0 := by omega
      simp [h1, h2, h3]
    · have h3 : (i + j + k + 1) % 2 ≠ 0 := by omega
      simp [h1, beq_false_of_ne h2, beq_false_of_ne h3]
    · have h3 : (i + j + k + 1) % 2 ≠ 0 := by omega
      simp [beq_false_of_ne h1, h2, beq_false_of_ne h3]
    · have h3 : (i + j + k + 1) % 2 = 0 := by omega
      simp [beq_false_of_ne h1, beq_false_of_ne h2, h3]
  have hs3 : (if (i + k) % 2 == 0 then (1 : Int) else -1) * (if (pos2 i k j + 1) % 2 == 0 then 1 else -1) = -sgn0 := by
    unfold pos2 sgn0
    have hnk : ¬ (k < j) := by omega
    simp only [hij, hnk, ↓reduceIte, Nat.sub_zero]
    by_cases h1 : (i + k) % 2 = 0 <;> by_cases h2 : (j - 1 + 1) % 2 = 0
    · have h3 : (i + j + k + 1) % 2 ≠ 0 := by omega
      simp [h1, h2, beq_false_of_ne h3]
    · have h3 : (i + j + k + 1) % 2 = 0 := by omega
      simp [h1, beq_false_of_ne h2, h3]
    · have h3 : (i + j + k + 1) % 2 = 0 := by omega
      simp [beq_false_of_ne h1, h2, h3]
    · have h3 : (i + j + k + 1) % 2 ≠ 0 := by omega
      simp [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]
  rw [hs1, hs2, hs3]
  refine qA (qC (qF (qg n _ _)) (qB _)) ?_
  refine qA (qF (qg n _ _)) ?_
  refine qA (qD (g := fun _ => 0) (fun r hr => ?_)) (qa n)
  refine qA (qC (qF (qg n _ _)) (qB _)) ?_
  refine qA (qF (qg n _ _)) ?_
  have hi_lt : I.getD i 0 < n := hIlt _ (qq I 0 i (Nat.lt_trans hij (Nat.lt_trans hjk hk)))
  have hj_lt : I.getD j 0 < n := hIlt _ (qq I 0 j (Nat.lt_trans hjk hk))
  have hk_lt : I.getD k 0 < n := hIlt _ (qq I 0 k hk)
  let ev := evalAlt f (r :: eraseAt i (eraseAt j (eraseAt k I)))
  have hterm : ∀ m, m < n →
      ratEq (RatQ.ofInt sgn0 * (c (I.getD i 0) (I.getD j 0) m * c m (I.getD k 0) r) * ev +
             RatQ.ofInt sgn0 * (c (I.getD j 0) (I.getD k 0) m * c m (I.getD i 0) r) * ev +
             RatQ.ofInt (-sgn0) * (c (I.getD i 0) (I.getD k 0) m * c m (I.getD j 0) r) * ev)
        ((RatQ.ofInt sgn0 *
          (c (I.getD i 0) (I.getD j 0) m * c m (I.getD k 0) r +
           c (I.getD j 0) (I.getD k 0) m * c m (I.getD i 0) r +
           c (I.getD k 0) (I.getD i 0) m * c m (I.getD j 0) r)) * ev) := by
    intro m hm
    have hskew : ratEq (-(c (I.getD i 0) (I.getD k 0) m)) (c (I.getD k 0) (I.getD i 0) m) := by
      have h0 := hLie.2.2.1 _ _ m hi_lt hk_lt hm
      have h1 := qC (qB (-(c (I.getD i 0) (I.getD k 0) m))) h0
      have hl : ratEq (-(c (I.getD i 0) (I.getD k 0) m) + (c (I.getD i 0) (I.getD k 0) m + c (I.getD k 0) (I.getD i 0) m))
          (c (I.getD k 0) (I.getD i 0) m) :=
        qA (qF (qQ _ _ _))
          (qA (qC (qA (qe _ _) (qi _)) (qB _))
            (qY _))
      exact qF (qA (qF hl) (qA h1 (qJ _)))
    have ht3 : ratEq (RatQ.ofInt (-sgn0) * (c (I.getD i 0) (I.getD k 0) m * c m (I.getD j 0) r) * ev)
        (RatQ.ofInt sgn0 * (c (I.getD k 0) (I.getD i 0) m * c m (I.getD j 0) r) * ev) := by
      apply qE _ (qB ev)
      refine qA (zg (RatQ.ofInt sgn0) _) ?_
      refine qA (qF (ratEq_mul_neg (RatQ.ofInt sgn0) _)) ?_
      exact qE (qB _)
        (qA (qF (zg _ _)) (qE hskew (qB _)))
    refine qA (qC (qB _) ht3) ?_
    refine qA (qC (qF (qz _ _ ev)) (qB _)) ?_
    refine qA (qF (qz _ _ ev)) ?_
    apply qE _ (qB ev)
    refine qA (qC (qF (qy _ _ _)) (qB _)) ?_
    exact qF (qy _ _ _)
  refine qA (qD hterm) ?_
  refine qA (qF (zY n _ ev)) ?_
  refine qA (qE (qF (qn n (RatQ.ofInt sgn0) _)) (qB ev)) ?_
  have hjac := hLie.2.2.2 _ _ _ r hi_lt hj_lt hk_lt hr
  exact qA (qE (qA (qE (qB _) hjac) (qI _)) (qB _))
    (qL _)

private lemma ceRaw_sq_partB_zero {n : Nat} {c : Nat → Nat → Nat → RatQ} (f : List Nat → RatQ)
    (I : List Nat) :
    ratEq (sumPairs I.length (cePartB n c f I)) 0 := by
  let len := I.length
  let T_B : Nat → Nat → Nat → Nat → RatQ := fun a b c' d =>
    if a < b && c' < d && c' != a && c' != b && d != a && d != b then
      sumRatQ n (fun m => sumRatQ n (fun r =>
        RatQ.ofInt ((if (a + b) % 2 == 0 then 1 else -1) *
          (if (pos2 a b c' + 1 + (pos2 a b d + 1)) % 2 == 0 then 1 else -1)) *
        (c (I.getD a 0) (I.getD b 0) m * c (I.getD c' 0) (I.getD d 0) r) *
        evalAlt f (r :: m :: eraseTwo (eraseTwo I a b) (pos2 a b c') (pos2 a b d))))
    else 0
  have hB_eq : ratEq (sumPairs len (cePartB n c f I))
      (sumRatQ len (fun b => sumRatQ len (fun a => sumRatQ len (fun d => sumRatQ len (fun c' => T_B a b c' d))))) := by
    refine qA (sumPairs_eq_full len (cePartB n c f I)) ?_
    apply qD
    intro b hb
    apply qD
    intro a _
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte]
      unfold cePartB
      have h1 : ratEq (sumRatQ n (fun m =>
          RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m *
          sumPairs (len - 2) (fun u v => sumRatQ n (fun r =>
            RatQ.ofInt (if (u + 1 + (v + 1)) % 2 == 0 then 1 else -1) *
            c ((eraseTwo I a b).getD u 0) ((eraseTwo I a b).getD v 0) r *
            evalAlt f (r :: m :: eraseTwo (eraseTwo I a b) u v)))))
        (sumPairs (len - 2) (fun u v =>
          sumRatQ n (fun m => sumRatQ n (fun r =>
            RatQ.ofInt ((if (a + b) % 2 == 0 then 1 else -1) * (if (u + 1 + (v + 1)) % 2 == 0 then 1 else -1)) *
            (c (I.getD a 0) (I.getD b 0) m * c ((eraseTwo I a b).getD u 0) ((eraseTwo I a b).getD v 0) r) *
            evalAlt f (r :: m :: eraseTwo (eraseTwo I a b) u v))))) := by
        have hpull : ∀ m, ratEq (RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m *
            sumPairs (len - 2) (fun u v => sumRatQ n (fun r =>
              RatQ.ofInt (if (u + 1 + (v + 1)) % 2 == 0 then 1 else -1) *
              c ((eraseTwo I a b).getD u 0) ((eraseTwo I a b).getD v 0) r *
              evalAlt f (r :: m :: eraseTwo (eraseTwo I a b) u v))))
          (sumPairs (len - 2) (fun u v => sumRatQ n (fun r =>
            RatQ.ofInt ((if (a + b) % 2 == 0 then 1 else -1) * (if (u + 1 + (v + 1)) % 2 == 0 then 1 else -1)) *
            (c (I.getD a 0) (I.getD b 0) m * c ((eraseTwo I a b).getD u 0) ((eraseTwo I a b).getD v 0) r) *
            evalAlt f (r :: m :: eraseTwo (eraseTwo I a b) u v)))) := by
          intro m
          unfold sumPairs
          let k0 := RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m
          have hL1 : ratEq (k0 * sumRatQ (len - 2) (fun v => sumRatQ v (fun u => sumRatQ n (fun r =>
              RatQ.ofInt (if (u + 1 + (v + 1)) % 2 == 0 then 1 else -1) *
              c ((eraseTwo I a b).getD u 0) ((eraseTwo I a b).getD v 0) r *
              evalAlt f (r :: m :: eraseTwo (eraseTwo I a b) u v)))))
            (sumRatQ (len - 2) (fun v => k0 * sumRatQ v (fun u => sumRatQ n (fun r =>
              RatQ.ofInt (if (u + 1 + (v + 1)) % 2 == 0 then 1 else -1) *
              c ((eraseTwo I a b).getD u 0) ((eraseTwo I a b).getD v 0) r *
              evalAlt f (r :: m :: eraseTwo (eraseTwo I a b) u v))))) :=
            qn (len - 2) k0 _
          refine qA hL1 (qD (fun v _ => ?_))
          have hL2 : ratEq (k0 * sumRatQ v (fun u => sumRatQ n (fun r =>
              RatQ.ofInt (if (u + 1 + (v + 1)) % 2 == 0 then 1 else -1) *
              c ((eraseTwo I a b).getD u 0) ((eraseTwo I a b).getD v 0) r *
              evalAlt f (r :: m :: eraseTwo (eraseTwo I a b) u v))))
            (sumRatQ v (fun u => k0 * sumRatQ n (fun r =>
              RatQ.ofInt (if (u + 1 + (v + 1)) % 2 == 0 then 1 else -1) *
              c ((eraseTwo I a b).getD u 0) ((eraseTwo I a b).getD v 0) r *
              evalAlt f (r :: m :: eraseTwo (eraseTwo I a b) u v)))) :=
            qn v k0 _
          refine qA hL2 (qD (fun u _ => ?_))
          have hL3 : ratEq (k0 * sumRatQ n (fun r =>
              RatQ.ofInt (if (u + 1 + (v + 1)) % 2 == 0 then 1 else -1) *
              c ((eraseTwo I a b).getD u 0) ((eraseTwo I a b).getD v 0) r *
              evalAlt f (r :: m :: eraseTwo (eraseTwo I a b) u v)))
            (sumRatQ n (fun r => k0 * (
              RatQ.ofInt (if (u + 1 + (v + 1)) % 2 == 0 then 1 else -1) *
              c ((eraseTwo I a b).getD u 0) ((eraseTwo I a b).getD v 0) r *
              evalAlt f (r :: m :: eraseTwo (eraseTwo I a b) u v)))) :=
            qn n k0 _
          refine qA hL3 (qD (fun r _ => ?_))
          exact ratEq_rearr5 _ _ _ _ _
        exact qA (qD (fun m _ => hpull m)) (qF (sumPairs_comm_sumRatQ (len - 2) n _))
      refine qA h1 ?_
      refine qA (sumPairs_eq_full (len - 2) _) ?_
      have hre_v := zu (len := len) hab hb (fun d =>
        sumRatQ len (fun c' => T_B a b c' d))
      have hre_v_end : ratEq (sumRatQ len (fun i => if (i == a || i == b) = true then 0 else sumRatQ len (fun c' => T_B a b c' i)))
          (sumRatQ len (fun d => sumRatQ len (fun c' => T_B a b c' d))) := by
        apply qD
        intro d _
        by_cases hda : d = a
        · subst hda; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
          refine qF (qA (qD (g := fun _ => 0) (fun c' _ => ?_)) (qa len))
          unfold T_B; simp [qB]
        · by_cases hdb : d = b
          · subst hdb; simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte]
            refine qF (qA (qD (g := fun _ => 0) (fun c' _ => ?_)) (qa len))
            unfold T_B; simp [qB]
          · simp [beq_false_of_ne hda, beq_false_of_ne hdb, qB]
      refine qA ?_ (qA hre_v hre_v_end)
      apply qD
      intro v _
      have hre_u := zu (len := len) hab hb (fun c' => T_B a b c' (unpos2 a b v))
      have hre_u_end : ratEq (sumRatQ len (fun i => if (i == a || i == b) = true then 0 else T_B a b i (unpos2 a b v)))
          (sumRatQ len (fun c' => T_B a b c' (unpos2 a b v))) := by
        apply qD
        intro c' _
        by_cases hca : c' = a
        · subst hca; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
          unfold T_B; simp [qB]
        · by_cases hcb : c' = b
          · subst hcb; simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte]
            unfold T_B; simp [qB]
          · simp [beq_false_of_ne hca, beq_false_of_ne hcb, qB]
      refine qA ?_ (qA hre_u hre_u_end)
      apply qD
      intro u _
      have hne_v := (unpos2_spec (t := v) hab).2
      have hne_u := (unpos2_spec (t := u) hab).2
      unfold T_B
      by_cases huv : u < v
      · have hcd : unpos2 a b u < unpos2 a b v := unpos2_mono hab huv
        simp only [huv, hab, hcd, decide_true, bne_iff_ne.mpr hne_u.1, bne_iff_ne.mpr hne_u.2,
          bne_iff_ne.mpr hne_v.1, bne_iff_ne.mpr hne_v.2, Bool.and_true, ↓reduceIte]
        rw [pos2_unpos2 hab, pos2_unpos2 hab, eraseTwo_getD hab I 0, eraseTwo_getD hab I 0]
        exact qB _
      · have hnotcd : ¬ (unpos2 a b u < unpos2 a b v) := by
          intro hlt
          by_cases heq : u = v
          · subst heq; omega
          · have hvu : v < u := by omega
            have := unpos2_mono hab hvu; omega
        simp only [huv, hnotcd, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact qB 0
    · simp only [hab, ↓reduceIte]
      refine qF (qA (qD (g := fun _ => 0) (fun d _ => ?_)) (qa len))
      refine qA (qD (g := fun _ => 0) (fun c' _ => ?_)) (qa len)
      unfold T_B; simp [hab, qB]
  have hTB_skew : ∀ a b c' d, ratEq (T_B c' d a b) (-(T_B a b c' d)) := by
    intro a b c' d
    unfold T_B
    by_cases hcond : a < b ∧ c' < d ∧ c' ≠ a ∧ c' ≠ b ∧ d ≠ a ∧ d ≠ b
    · rcases hcond with ⟨hab, hcd, hca, hcb, hda, hdb⟩
      simp only [hab, hcd, decide_true, bne_iff_ne.mpr hca, bne_iff_ne.mpr hcb,
        bne_iff_ne.mpr hda, bne_iff_ne.mpr hdb, bne_iff_ne.mpr (Ne.symm hca),
        bne_iff_ne.mpr (Ne.symm hcb), bne_iff_ne.mpr (Ne.symm hda),
        bne_iff_ne.mpr (Ne.symm hdb), Bool.and_true, ↓reduceIte]
      refine qA (zA n n _) ?_
      refine qA ?_ (sumRatQ_neg n _)
      apply qD
      intro m _
      refine qA ?_ (sumRatQ_neg n _)
      apply qD
      intro r _
      have hsgn : ((if (c' + d) % 2 == 0 then (1 : Int) else -1) *
          (if (pos2 c' d a + 1 + (pos2 c' d b + 1)) % 2 == 0 then 1 else -1)) =
          ((if (a + b) % 2 == 0 then 1 else -1) *
          (if (pos2 a b c' + 1 + (pos2 a b d + 1)) % 2 == 0 then 1 else -1)) := by
        have hpar_eq : (c' + d + (pos2 c' d a + 1 + (pos2 c' d b + 1))) % 2 =
            (a + b + (pos2 a b c' + 1 + (pos2 a b d + 1))) % 2 := by
          unfold pos2
          by_cases h1 : c' < a <;> by_cases h2 : d < a <;>
          by_cases h3 : c' < b <;> by_cases h4 : d < b <;>
          by_cases h5 : a < c' <;> by_cases h6 : b < c' <;>
          by_cases h7 : a < d <;> by_cases h8 : b < d <;>
          simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte] <;> omega
        have hmul_sgn : ∀ x y : Nat,
            (if x % 2 == 0 then (1 : Int) else -1) * (if y % 2 == 0 then 1 else -1) =
            if (x + y) % 2 == 0 then 1 else -1 := by
          intro x y
          by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0
          · have hxy : (x + y) % 2 = 0 := by omega
            simp [hx, hy, hxy]
          · have hxy : (x + y) % 2 ≠ 0 := by omega
            simp [hx, beq_false_of_ne hy, beq_false_of_ne hxy]
          · have hxy : (x + y) % 2 ≠ 0 := by omega
            simp [beq_false_of_ne hx, hy, beq_false_of_ne hxy]
          · have hxy : (x + y) % 2 = 0 := by omega
            simp [beq_false_of_ne hx, beq_false_of_ne hy, hxy]
        rw [hmul_sgn, hmul_sgn, hpar_eq]
      rw [hsgn]
      rw [eraseFour_symm hcd hab hca hcb hda hdb I]
      have hsw_ev := evalAlt_cons_swap f m r (eraseTwo (eraseTwo I a b) (pos2 a b c') (pos2 a b d))
      refine qA (qE (qE (qB _) (qU _ _)) hsw_ev) ?_
      exact ratEq_mul_neg _ _
    · have h1 : (decide (a < b) && decide (c' < d) && (c' != a) && (c' != b) && (d != a) && (d != b)) = false := by
        cases h : (decide (a < b) && decide (c' < d) && (c' != a) && (c' != b) && (d != a) && (d != b)) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
          exact absurd ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩ hcond
      have h2 : (decide (c' < d) && decide (a < b) && (a != c') && (a != d) && (b != c') && (b != d)) = false := by
        cases h : (decide (c' < d) && decide (a < b) && (a != c') && (a != d) && (b != c') && (b != d)) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
          exact absurd ⟨h.1.1.1.1.2, h.1.1.1.1.1, Ne.symm h.1.1.1.2, Ne.symm h.1.2, Ne.symm h.1.1.2, Ne.symm h.2⟩ hcond
      rw [h1, h2]; rfl
  let S := sumRatQ len (fun b => sumRatQ len (fun a => sumRatQ len (fun d => sumRatQ len (fun c' => T_B a b c' d))))
  have hS_neg : ratEq S (-S) := by
    have hcomm1 : ratEq S (sumRatQ len (fun d => sumRatQ len (fun c' => sumRatQ len (fun b => sumRatQ len (fun a => T_B a b c' d))))) := by
      unfold S
      refine qA (qD (fun b _ => zA len len (fun a d => sumRatQ len (fun c' => T_B a b c' d)))) ?_
      refine qA (zA len len (fun b d => sumRatQ len (fun a => sumRatQ len (fun c' => T_B a b c' d)))) ?_
      apply qD
      intro d _
      refine qA (qD (fun b _ => zA len len (fun a c' => T_B a b c' d))) ?_
      exact zA len len (fun b c' => sumRatQ len (fun a => T_B a b c' d))
    refine qA hcomm1 ?_
    refine qA (qD (fun d _ => qD (fun c' _ =>
      qD (fun b _ => qD (fun a _ => hTB_skew c' d a b))))) ?_
    refine qA (qD (fun d _ => qD (fun c' _ =>
      qD (fun b _ => sumRatQ_neg len _)))) ?_
    refine qA (qD (fun d _ => qD (fun c' _ => sumRatQ_neg len _))) ?_
    refine qA (qD (fun d _ => sumRatQ_neg len _)) ?_
    exact sumRatQ_neg len _
  exact qA hB_eq (ratEq_zero_of_eq_neg hS_neg)

private lemma ceRaw_sq_zero {p n : Nat} {c : Nat → Nat → Nat → RatQ}
    (hLie : IsLieAlgFamily p n c) (f : List Nat → RatQ)
    {I : List Nat} (hinc : qT I) (hIlt : ∀ x, x ∈ I → x < n) :
    ratEq (ceRaw n c (ceRaw n c f) I) 0 := by
  unfold ceRaw
  have hstep1 : ratEq (sumPairs I.length (fun a b =>
      sumRatQ n (fun m =>
        RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m *
        evalAlt (ceRaw n c f) (m :: eraseTwo I a b))))
    (sumPairs I.length (fun a b =>
      sumRatQ n (fun m =>
        RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m *
        ceRaw n c f (m :: eraseTwo I a b)))) := by
    apply sumPairs_congr
    intro a b hab _
    apply qD
    intro m hm
    exact qE (qB _)
      (ceRaw_evalAlt_eq hLie f (eraseTwo_isStrictInc hab hinc)
        (fun z hz => hIlt z (eraseTwo_mem hab hz)) hm)
  refine qA hstep1 ?_
  have hsplit : ratEq (sumPairs I.length (fun a b =>
      sumRatQ n (fun m =>
        RatQ.ofInt (if (a + b) % 2 == 0 then 1 else -1) * c (I.getD a 0) (I.getD b 0) m *
        ceRaw n c f (m :: eraseTwo I a b))))
    (sumPairs I.length (cePartA n c f I) + sumPairs I.length (cePartB n c f I)) := by
    refine qA ?_ (sumPairs_add I.length (cePartA n c f I) (cePartB n c f I))
    apply sumPairs_congr
    intro a b hab hb
    unfold cePartA cePartB
    refine qA ?_ (qg n _ _)
    apply qD
    intro m _
    refine qA ?_ (qy _ _ _)
    apply qE (qB _)
    unfold ceRaw
    have hlen_m : (m :: eraseTwo I a b).length = (I.length - 2) + 1 := by
      simp only [List.length_cons, eraseTwo_length hab hb]
    rw [hlen_m]
    refine qA (sumPairs_succ_split (I.length - 2) _) ?_
    apply qC
    · apply qD
      intro t _
      apply qD
      intro r _
      have he : eraseTwo (m :: eraseTwo I a b) 0 (t + 1) = eraseAt t (eraseTwo I a b) := by
        rw [qV (Nat.succ_pos t)]
        rfl
      rw [he]
      simp only [Nat.zero_add, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact qB _
    · apply sumPairs_congr
      intro u v huv _
      apply qD
      intro r _
      have he : eraseTwo (m :: eraseTwo I a b) (u + 1) (v + 1) = m :: eraseTwo (eraseTwo I a b) u v := by
        rw [qV (Nat.succ_lt_succ huv), qV huv]
        rfl
      rw [he]
      simp only [List.getD, List.getElem?_cons_succ]
      exact qB _
  exact qA hsplit
    (qA (qC (ceRaw_sq_partA_zero hLie f hIlt) (ceRaw_sq_partB_zero f I))
      (qJ 0))

private lemma ceMatrix_comp_zero {p n : Nat} {c : Nat → Nat → Nat → RatQ}
    (hLie : IsLieAlgFamily p n c) (q : Nat) :
    MatEqQ (binom n (q + 2)) (binom n q)
      (matMulQ (binom n (q + 1)) (ceMatrix n c (q + 1)) (ceMatrix n c q)) matZeroQ := by
  intro rIdx cIdx hr hc
  have hr' : rIdx < (incTuples n (q + 2)).length := by rw [zj]; exact hr
  rcases zT n (q + 2) _ (qq _ [] rIdx hr') with ⟨_, hIinc, hIlt⟩
  exact qA (matMul_ceMatrix_eq_ceRaw hr hc) (ceRaw_sq_zero hLie _ hIinc hIlt)

end ChevalleyEilenbergComplex


section UCTAndConcreteWitness

-- ============================================================================
-- Section 5A: Universal DVR Chevalley-Eilenberg Theorem & UCT
-- ============================================================================

private lemma zw : ∀ (n q : Nat), n < q → binom n q = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, q + 1, h => by
    simp only [binom]
    rw [zw n (q + 1) (by omega), zw n q (by omega)]

private lemma matEqQ_zero_mul (m k r : Nat) (A : MatQ) :
    MatEqQ m r (matMulQ k matZeroQ A) matZeroQ := by
  intro i j _ _
  simp only [matMulQ, matZeroQ]
  refine qA (qD (g := fun _ => 0) (fun t _ => qL _)) (qa k)

private lemma matEqQ_mul_zero (m k r : Nat) (A : MatQ) :
    MatEqQ m r (matMulQ k A matZeroQ) matZeroQ := by
  intro i j _ _
  simp only [matMulQ, matZeroQ]
  refine qA (qD (g := fun _ => 0) (fun t _ => qI _)) (qa k)

private lemma matRankQ_comp_zero_le {m k r ρ₁ ρ₂ : Nat} {A B : MatQ}
    (hcomp : MatEqQ m r (matMulQ k A B) matZeroQ)
    (hA : MatRankQ m k A ρ₂) (hB : MatRankQ k r B ρ₁) :
    ρ₁ + ρ₂ ≤ k := by
  rcases hA with ⟨hρ₂m, hρ₂k, UA, VA, hUA, hVA, hEqA⟩
  rcases hB with ⟨hρ₁k, hρ₁r, UB, VB, hUB, hVB, hEqB⟩
  rcases hUA with ⟨UAinv, hUA_lr, _⟩
  rcases hVA with ⟨VAinv, hVA_lr, hVA_rl⟩
  rcases hUB with ⟨UBinv, hUB_lr, hUB_rl⟩
  rcases hVB with ⟨VBinv, _, hVB_rl⟩
  let W : MatQ := matMulQ k VAinv UBinv
  let Winv : MatQ := matMulQ k UB VA
  have hWW : MatEqQ k k (matMulQ k W Winv) matIdQ := by
    refine qG (qO VAinv UBinv Winv) ?_
    have hmid : MatEqQ k k (matMulQ k UBinv Winv) VA := by
      refine qG (qp (qO UBinv UB VA)) ?_
      refine qG (qH hUB_rl (qR k k VA)) (qj k k VA)
    exact qG (qH (qR k k VAinv) hmid) hVA_rl
  have hDWD : MatEqQ m r (matMulQ k (matMulQ k (diagIdQ ρ₂) W) (diagIdQ ρ₁)) matZeroQ := by
    have h1 : MatEqQ m r (matMulQ k (matMulQ k (diagIdQ ρ₂) W) (diagIdQ ρ₁))
        (matMulQ k (matMulQ k (matMulQ k (matMulQ m UA A) VA) W) (matMulQ r (matMulQ k UB B) VB)) :=
      qH (qH (qp hEqA) (qR k k W)) (qp hEqB)
    refine qG h1 ?_
    have hVW : MatEqQ m k (matMulQ k (matMulQ k (matMulQ m UA A) VA) W)
        (matMulQ k (matMulQ m UA A) UBinv) := by
      refine qG (qO (matMulQ m UA A) VA W) ?_
      have hVW0 : MatEqQ k k (matMulQ k VA W) UBinv := by
        refine qG (qp (qO VA VAinv UBinv)) ?_
        refine qG (qH hVA_lr (qR k k UBinv)) (qj k k UBinv)
      exact qH (qR m k _) hVW0
    refine qG (qH hVW (qR k r _)) ?_
    refine qG (qO (matMulQ m UA A) UBinv (matMulQ r (matMulQ k UB B) VB)) ?_
    have hUBB : MatEqQ k r (matMulQ k UBinv (matMulQ r (matMulQ k UB B) VB)) (matMulQ r B VB) := by
      refine qG (qp (qO UBinv (matMulQ k UB B) VB)) ?_
      refine qH ?_ (qR r r VB)
      refine qG (qp (qO UBinv UB B)) ?_
      exact qG (qH hUB_rl (qR k r B)) (qj k r B)
    refine qG (qH (qR m k _) hUBB) ?_
    refine qG (qp (qO (matMulQ m UA A) B VB)) ?_
    refine qG (qH (qO UA A B) (qR r r VB)) ?_
    refine qG (qH (qH (qR m m UA) hcomp) (qR r r VB)) ?_
    exact qG (qH (matEqQ_mul_zero m m r UA) (qR r r VB)) (matEqQ_zero_mul m r r VB)
  have hW_zero : ∀ i j, i < ρ₂ → j < ρ₁ → ratEq (W i j) 0 := by
    intro i j hi hj
    have h0 := hDWD i j (Nat.lt_of_lt_of_le hi hρ₂m) (Nat.lt_of_lt_of_le hj hρ₁r)
    simp only [matMulQ, matZeroQ] at h0
    have hcol : ratEq (sumRatQ k (fun t =>
        sumRatQ k (fun s => diagIdQ ρ₂ i s * W s t) * diagIdQ ρ₁ t j))
        (sumRatQ k (fun s => diagIdQ ρ₂ i s * W s j)) := by
      have hs := qX (Nat.lt_of_lt_of_le hj hρ₁k)
        (fun t => sumRatQ k (fun s => diagIdQ ρ₂ i s * W s t) * diagIdQ ρ₁ t j) (fun t _ hne => by
          unfold diagIdQ
          simp only [beq_false_of_ne hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact qI _)
      refine qA hs ?_
      unfold diagIdQ
      simp only [beq_self_eq_true, hj, decide_true, Bool.and_true, ↓reduceIte]
      exact qc _
    have hrow : ratEq (sumRatQ k (fun s => diagIdQ ρ₂ i s * W s j)) (W i j) := by
      have hs := qX (Nat.lt_of_lt_of_le hi hρ₂k)
        (fun s => diagIdQ ρ₂ i s * W s j) (fun s _ hne => by
          unfold diagIdQ
          simp only [beq_false_of_ne (Ne.symm hne), Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact qL _)
      refine qA hs ?_
      unfold diagIdQ
      simp only [beq_self_eq_true, hi, decide_true, Bool.and_true, ↓reduceIte]
      exact qw _
    exact qA (qF (qA hcol hrow)) h0
  let P : MatQ := fun i t => W i (ρ₁ + t)
  let Q : MatQ := fun t j => Winv (ρ₁ + t) j
  have hPQ : MatEqQ ρ₂ ρ₂ (matMulQ (k - ρ₁) P Q) matIdQ := by
    intro i j hi hj
    have hsplit : ∀ (a b : Nat) (g : Nat → RatQ),
        ratEq (sumRatQ (a + b) g) (sumRatQ a g + sumRatQ b (fun t => g (a + t))) := by
      intro a b g
      induction b with
      | zero => simp only [Nat.add_zero, sumRatQ]; exact qF (qJ _)
      | succ b' ih =>
        have hadd : a + (b' + 1) = (a + b') + 1 := by omega
        rw [hadd]
        simp only [sumRatQ]
        exact qA (qC ih (qB _)) (qQ _ _ _)
    have hWWij := hWW i j (Nat.lt_of_lt_of_le hi hρ₂k) (Nat.lt_of_lt_of_le hj hρ₂k)
    simp only [matMulQ] at hWWij ⊢
    have hka : ρ₁ + (k - ρ₁) = k := by omega
    have hsp := hsplit ρ₁ (k - ρ₁) (fun s => W i s * Winv s j)
    rw [hka] at hsp
    have hpre0 : ratEq (sumRatQ ρ₁ (fun s => W i s * Winv s j)) 0 :=
      qA (qD (g := fun _ => 0) (fun s hs =>
        qA (qE (hW_zero i s hi hs) (qB _)) (qL _))) (qa ρ₁)
    have htail : ratEq (sumRatQ k (fun s => W i s * Winv s j)) (sumRatQ (k - ρ₁) (fun t => P i t * Q t j)) :=
      qA hsp (qA (qC hpre0 (qB _)) (qY _))
    exact qA (qF htail) hWWij
  have hle : ρ₂ ≤ k - ρ₁ := no_surj_smaller_Q ρ₂ (k - ρ₁) P Q hPQ
  omega

private lemma isGenericBetti_unique {n : Nat} {c : Nat → Nat → Nat → RatQ} {q b₁ b₂ : Nat}
    (h1 : IsGenericBetti n c q b₁) (h2 : IsGenericBetti n c q b₂) : b₁ = b₂ := by
  rcases h1 with ⟨ρP1, ρC1, hP1, hC1, hsum1⟩
  rcases h2 with ⟨ρP2, ρC2, hP2, hC2, hsum2⟩
  have hC : ρC1 = ρC2 := matRankQ_unique hC1 hC2
  have hP : ρP1 = ρP2 := by
    by_cases hq : q = 0
    · simp only [hq, ↓reduceIte] at hP1 hP2; omega
    · simp only [hq, ↓reduceIte] at hP1 hP2; exact matRankQ_unique hP1 hP2
  omega

private lemma isSpecialBetti_unique {p n : Nat} (hp : IsPrimeNat p) {c : Nat → Nat → Nat → RatQ} {q b₁ b₂ : Nat}
    (h1 : IsSpecialBetti p n c q b₁) (h2 : IsSpecialBetti p n c q b₂) : b₁ = b₂ := by
  rcases h1 with ⟨ρP1, ρC1, hP1, hC1, hsum1⟩
  rcases h2 with ⟨ρP2, ρC2, hP2, hC2, hsum2⟩
  have hC : ρC1 = ρC2 := matRankFp_unique hp hC1 hC2
  have hP : ρP1 = ρP2 := by
    by_cases hq : q = 0
    · simp only [hq, ↓reduceIte] at hP1 hP2; omega
    · simp only [hq, ↓reduceIte] at hP1 hP2; exact matRankFp_unique hp hP1 hP2
  omega

private lemma zC {p : Nat} (hp : IsPrimeNat p) (n : Nat) :
    IsInvMatLoc p n matIdQ := by
  have hloc : IsLocIntMat p n n matIdQ := fun i j _ _ => by
    unfold matIdQ; split <;> exact zF hp _
  exact ⟨hloc, matIdQ, hloc, qj n n matIdQ, qj n n matIdQ⟩

private lemma hasSNF_zero_rows {p r : Nat} (hp : IsPrimeNat p) (M : MatQ) :
    HasSNF p 0 r M 0 (fun _ => 0) := by
  refine ⟨Nat.le_refl 0, Nat.zero_le r, fun _ _ _ _ => Nat.le_refl 0, matIdQ, matIdQ,
    zC hp 0, zC hp r, fun i _ hi _ => by omega⟩

private lemma exists_snf_prefix {p n : Nat} {c : Nat → Nat → Nat → RatQ}
    (hp : IsPrimeNat p) (hLie : IsLieAlgFamily p n c) :
    ∀ K : Nat, ∃ (ρF τF : Nat → Nat),
      ∀ q, q < K → ∃ exps : Nat → Nat,
        HasSNF p (binom n (q + 1)) (binom n q) (ceMatrix n c q) (ρF q) exps ∧
        τF q = countPos (ρF q) exps := by
  intro K
  induction K with
  | zero => exact ⟨fun _ => 0, fun _ => 0, fun _ h => by omega⟩
  | succ k ih =>
    rcases ih with ⟨ρF, τF, hih⟩
    rcases hasSNF_exists hp (binom n (k + 1)) (binom n k) (ceMatrix n c k)
      (zG hp hLie k) with ⟨ρk, expsk, hsnfk⟩
    refine ⟨fun q => if q == k then ρk else ρF q,
            fun q => if q == k then countPos ρk expsk else τF q, ?_⟩
    intro q hq
    by_cases hqk : q = k
    · subst hqk
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨expsk, hsnfk, rfl⟩
    · simp only [beq_false_of_ne hqk, Bool.false_eq_true, ↓reduceIte]
      exact hih q (by omega)

private lemma altSumInt_add (k : Nat) (f g : Nat → Nat) :
    altSumInt k (fun q => f q + g q) = altSumInt k f + altSumInt k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [altSumInt, ih]
    by_cases hm : m % 2 = 0
    · simp only [hm, beq_self_eq_true, ↓reduceIte]; omega
    · simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte]; omega

private lemma altSumInt_congr {k : Nat} {f g : Nat → Nat} (h : ∀ q, q < k → f q = g q) :
    altSumInt k f = altSumInt k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [altSumInt]
    rw [ih (fun q hq => h q (Nat.lt_succ_of_lt hq)), h m (Nat.lt_succ_self m)]

private lemma altSumInt_telescope (k : Nat) (f : Nat → Nat) :
    altSumInt (k + 1) (fun q => (if q = 0 then 0 else f (q - 1)) + f q) =
      if k % 2 == 0 then (f k : Int) else -(f k : Int) := by
  induction k with
  | zero => simp [altSumInt]
  | succ m ih =>
    simp only [altSumInt] at ih ⊢
    rw [ih]
    have hne : m + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, beq_self_eq_true, beq_false_of_ne hm1, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [beq_false_of_ne hm, hm1, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      omega

private lemma altSumInt_binom (n : Nat) :
    altSumInt (n + 1) (fun q => binom n q) = if n = 0 then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hne : m + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hsplit : altSumInt (m + 2) (fun q => binom (m + 1) q) =
        altSumInt (m + 2) (fun q => (if q = 0 then 0 else binom m (q - 1)) + binom m q) := by
      apply altSumInt_congr
      intro q _
      cases q with
      | zero => simp [binom]
      | succ q' => simp [binom]; omega
    rw [hsplit, altSumInt_telescope (m + 1) (fun q => binom m q)]
    rw [zw m (m + 1) (Nat.lt_succ_self m)]
    split <;> rfl

private lemma universal_dvr_ce_theorem (p n : Nat) (c : Nat → Nat → Nat → RatQ)
    (hp : IsPrimeNat p) (hLie : IsLieAlgFamily p n c) :
    (∀ q : Nat,
      MatEqQ (binom n (q + 2)) (binom n q)
        (matMulQ (binom n (q + 1)) (ceMatrix n c (q + 1)) (ceMatrix n c q)) matZeroQ) ∧
    (∀ q : Nat, ∃ (ρ : Nat) (exps : Nat → Nat),
      HasSNF p (binom n (q + 1)) (binom n q) (ceMatrix n c q) ρ exps) ∧
    (∀ q b₁ b₂ : Nat, IsGenericBetti n c q b₁ → IsGenericBetti n c q b₂ → b₁ = b₂) ∧
    (∀ q b₁ b₂ : Nat, IsSpecialBetti p n c q b₁ → IsSpecialBetti p n c q b₂ → b₁ = b₂) ∧
    (∃ (bGen bSpec τ : Nat → Nat),
      (∀ q : Nat, IsGenericBetti n c q (bGen q)) ∧
      (∀ q : Nat, IsSpecialBetti p n c q (bSpec q)) ∧
      (∀ q : Nat, IsTorsionJump p n c q (τ q)) ∧
      (∀ q : Nat, bSpec q = bGen q + (if q = 0 then 0 else τ (q - 1)) + τ q) ∧
      (∀ q : Nat, bGen q ≤ bSpec q) ∧
      ((∀ q : Nat, bSpec q = bGen q) ↔ (∀ q : Nat, τ q = 0)) ∧
      altSumInt (n + 1) bSpec = altSumInt (n + 1) bGen ∧
      altSumInt (n + 1) bGen = (if n = 0 then 1 else 0)) := by
  refine ⟨fun q => ceMatrix_comp_zero hLie q,
    fun q => hasSNF_exists hp _ _ _ (zG hp hLie q),
    fun _ _ _ h1 h2 => isGenericBetti_unique h1 h2,
    fun _ _ _ h1 h2 => isSpecialBetti_unique hp h1 h2, ?_⟩
  rcases exists_snf_prefix hp hLie n with ⟨ρF, τF, hpref⟩
  let ρ : Nat → Nat := fun q => if q < n then ρF q else 0
  let τ : Nat → Nat := fun q => if q < n then τF q else 0
  have hsnf_all : ∀ q : Nat, ∃ exps : Nat → Nat,
      HasSNF p (binom n (q + 1)) (binom n q) (ceMatrix n c q) (ρ q) exps ∧
      τ q = countPos (ρ q) exps := by
    intro q
    by_cases hq : q < n
    · simp only [ρ, τ, hq, ↓reduceIte]
      exact hpref q hq
    · simp only [ρ, τ, hq, ↓reduceIte]
      have h0 : binom n (q + 1) = 0 := zw n (q + 1) (by omega)
      rw [h0]
      exact ⟨fun _ => 0, hasSNF_zero_rows hp _, rfl⟩
  have hrankQ : ∀ q : Nat, MatRankQ (binom n (q + 1)) (binom n q) (ceMatrix n c q) (ρ q) := fun q => by
    rcases hsnf_all q with ⟨exps, hsnf, _⟩
    exact zm hp hsnf
  have hrankFp : ∀ q : Nat, MatRankFp p (binom n (q + 1)) (binom n q) (redModMat p (ceMatrix n c q)) (ρ q - τ q) := fun q => by
    rcases hsnf_all q with ⟨exps, hsnf, hτ⟩
    rw [hτ]
    exact zc hp (zG hp hLie q) hsnf
  have hτ_le_ρ : ∀ q : Nat, τ q ≤ ρ q := fun q => by
    rcases hsnf_all q with ⟨exps, _, hτ⟩
    rw [hτ]
    exact countPos_le (ρ q) exps
  have hsum_le : ∀ q : Nat, (if q = 0 then 0 else ρ (q - 1)) + ρ q ≤ binom n q := fun q => by
    cases q with
    | zero =>
      simp only [↓reduceIte, Nat.zero_add]
      exact (hrankQ 0).2.1
    | succ q' =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact matRankQ_comp_zero_le (ceMatrix_comp_zero hLie q') (hrankQ (q' + 1)) (hrankQ q')
  let bGen : Nat → Nat := fun q => binom n q - (if q = 0 then 0 else ρ (q - 1)) - ρ q
  let bSpec : Nat → Nat := fun q => bGen q + (if q = 0 then 0 else τ (q - 1)) + τ q
  have hbGen_eq : ∀ q : Nat, bGen q + ((if q = 0 then 0 else ρ (q - 1)) + ρ q) = binom n q := fun q => by
    have h := hsum_le q; dsimp only [bGen]; omega
  have hρn : ρ n = 0 := by simp [ρ]
  have hτn : τ n = 0 := by simp [τ]
  have heuler_gen : altSumInt (n + 1) bGen = if n = 0 then 1 else 0 := by
    have h1 := altSumInt_add (n + 1) bGen (fun q => (if q = 0 then 0 else ρ (q - 1)) + ρ q)
    have h2 : altSumInt (n + 1) (fun q => bGen q + ((if q = 0 then 0 else ρ (q - 1)) + ρ q)) =
        altSumInt (n + 1) (fun q => binom n q) :=
      altSumInt_congr (fun q _ => hbGen_eq q)
    have htel := altSumInt_telescope n ρ
    rw [hρn] at htel
    have htel0 : altSumInt (n + 1) (fun q => (if q = 0 then 0 else ρ (q - 1)) + ρ q) = 0 := by
      rw [htel]; split <;> rfl
    rw [h2, altSumInt_binom n, htel0, Int.add_zero] at h1
    exact h1.symm
  have heuler_spec : altSumInt (n + 1) bSpec = altSumInt (n + 1) bGen := by
    have h1 : altSumInt (n + 1) bSpec =
        altSumInt (n + 1) (fun q => bGen q + ((if q = 0 then 0 else τ (q - 1)) + τ q)) :=
      altSumInt_congr (fun q _ => by dsimp only [bSpec]; omega)
    rw [h1, altSumInt_add]
    have htel := altSumInt_telescope n τ
    rw [hτn] at htel
    have htel0 : altSumInt (n + 1) (fun q => (if q = 0 then 0 else τ (q - 1)) + τ q) = 0 := by
      rw [htel]; split <;> rfl
    rw [htel0, Int.add_zero]
  refine ⟨bGen, bSpec, τ, ?_, ?_, ?_, ?_, ?_, ?_, heuler_spec, heuler_gen⟩
  · intro q
    refine ⟨if q = 0 then 0 else ρ (q - 1), ρ q, ?_, hrankQ q, ?_⟩
    · by_cases hq : q = 0
      · simp [hq]
      · simp only [hq, ↓reduceIte]
        have hq1 : q - 1 + 1 = q := by omega
        have hr := hrankQ (q - 1)
        rw [hq1] at hr
        exact hr
    · have := hbGen_eq q; omega
  · intro q
    refine ⟨if q = 0 then 0 else ρ (q - 1) - τ (q - 1), ρ q - τ q, ?_, hrankFp q, ?_⟩
    · by_cases hq : q = 0
      · simp [hq]
      · simp only [hq, ↓reduceIte]
        have hq1 : q - 1 + 1 = q := by omega
        have hr := hrankFp (q - 1)
        rw [hq1] at hr
        exact hr
    · by_cases hq : q = 0
      · subst hq
        have h1 := hbGen_eq 0
        have h2 := hτ_le_ρ 0
        simp only [↓reduceIte] at h1 ⊢
        dsimp only [bSpec]; simp only [↓reduceIte]; omega
      · have h1 := hbGen_eq q
        have h2 := hτ_le_ρ q
        have h3 := hτ_le_ρ (q - 1)
        simp only [hq, ↓reduceIte] at h1 ⊢
        dsimp only [bSpec]; simp only [hq, ↓reduceIte]; omega
  · intro q
    rcases hsnf_all q with ⟨exps, hsnf, hτ⟩
    exact ⟨ρ q, exps, hsnf, hτ⟩
  · intro q; rfl
  · intro q; dsimp only [bSpec]; omega
  · constructor
    · intro h q
      have hq := h q
      dsimp only [bSpec] at hq
      omega
    · intro h q
      dsimp only [bSpec]
      by_cases hq0 : q = 0
      · subst hq0; simp [h 0]
      · simp [hq0, h q, h (q - 1)]

-- ============================================================================
-- Section 5B: Concrete Reductive-to-Nilpotent Witness (sl2Contraction p)
-- ============================================================================

private lemma zl {a b : Int} (h : a = b) : ratEq (RatQ.ofInt a) (RatQ.ofInt b) := by
  subst h; exact qB _

private lemma zS (a : Int) (b : Nat) (c : Int) :
    ratEq (RatQ.mk a b * RatQ.ofInt c) (RatQ.mk (a * c) b) := by
  have h := mkReduced_spec (a * c) ((b + 1) * 1) (by omega)
  change (RatQ.mkReduced (a * c) ((b + 1) * 1)).num * ((b + 1 : Nat) : Int) =
         (a * c) * ((RatQ.mkReduced (a * c) ((b + 1) * 1)).den : Int)
  simpa [Nat.mul_one] using h

private lemma isLocInt_sl2Contraction {p : Nat} (hp : IsPrimeNat p) (i j k : Nat) :
    IsLocInt p (sl2Contraction p i j k) := by
  unfold sl2Contraction
  repeat (split; exact zF hp _)
  exact zF hp 0

private def qP (p : Nat) (i : Nat) : Int :=
  if i == 0 then 1 else (p : Int)

private lemma zv (p i j k : Nat) (hi : i < 3) (hj : j < 3) (hk : k < 3) :
    ratEq (sl2Contraction p i j k * RatQ.ofInt (qP p k))
          (RatQ.ofInt (qP p i) * RatQ.ofInt (qP p j) * sl2Std i j k) := by
  have hmul3 : ∀ a b c d e : Int, a * b = c * d * e →
      ratEq (RatQ.ofInt a * RatQ.ofInt b) (RatQ.ofInt c * RatQ.ofInt d * RatQ.ofInt e) := by
    intro a b c d e h
    refine qA (qZ a b) ?_
    refine qA ?_ (qF (qA (qE (qZ c d) (qB _)) (qZ (c * d) e)))
    exact zl h
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
  (dsimp only [sl2Contraction, sl2Std, qP];
   simp;
   first
   | exact hmul3 _ _ _ _ _ (by omega)
   | exact hmul3 _ _ _ _ _ (by
       rw [Int.neg_mul, Int.mul_neg, Int.mul_assoc 2, Int.mul_comm 2 ((p : Int) * (p : Int))])
   | exact hmul3 _ _ _ _ _ (by
       rw [Int.mul_assoc 2, Int.mul_comm 2 ((p : Int) * (p : Int))]))

private lemma sl2Std_jacobi : ∀ i j k r : Nat, i < 3 → j < 3 → k < 3 → r < 3 →
    ratEq (sumRatQ 3 (fun m =>
      sl2Std i j m * sl2Std m k r + sl2Std j k m * sl2Std m i r + sl2Std k i m * sl2Std m j r)) 0 := by
  intro i j k r hi hj hk hr
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
  rfl

private lemma isLieAlgFamily_sl2Contraction {p : Nat} (hp : IsPrimeNat p) :
    IsLieAlgFamily p 3 (sl2Contraction p) := by
  refine ⟨fun i j k _ _ _ => isLocInt_sl2Contraction hp i j k, ?_, ?_, ?_⟩
  · intro i k hi hk
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    exact qB 0
  · intro i j k hi hj hk
    have hadd0 : ∀ a b : Int, a + b = 0 → ratEq (RatQ.ofInt a + RatQ.ofInt b) 0 := fun a b h =>
      qA (ratEq_ofInt_add a b) (zl h)
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    (dsimp only [sl2Contraction]; exact hadd0 _ _ (by omega))
  · intro i j k r hi hj hk hr
    have hp_pos : (p : Int) ≠ 0 := by have := hp.1; omega
    have hdr_ne : qP p r ≠ 0 := by
      unfold qP; split
      · omega
      · exact hp_pos
    have hmul_eq : ∀ a b t u, a < 3 → b < 3 → t < 3 → u < 3 →
        ratEq (sl2Contraction p a b t * sl2Contraction p t u r * RatQ.ofInt (qP p r) * RatQ.ofInt (qP p t))
              (RatQ.ofInt (qP p a * qP p b * qP p u) * (sl2Std a b t * sl2Std t u r) * RatQ.ofInt (qP p t)) := by
      intro a b t u ha hb ht hu
      have h1 := zv p a b t ha hb ht
      have h2 := zv p t u r ht hu hr
      have hl : ratEq (sl2Contraction p a b t * sl2Contraction p t u r * RatQ.ofInt (qP p r) * RatQ.ofInt (qP p t))
          ((sl2Contraction p a b t * RatQ.ofInt (qP p t)) * (sl2Contraction p t u r * RatQ.ofInt (qP p r))) := by
        refine qA (qE (qM _ _ _) (qB _)) ?_
        refine qA (qM _ _ _) ?_
        refine qA (qE (qB _) (qU _ _)) ?_
        exact qF (qM _ _ _)
      refine qA hl (qA (qE h1 h2) ?_)
      have hof : ratEq (RatQ.ofInt (qP p a) * RatQ.ofInt (qP p b)) (RatQ.ofInt (qP p a * qP p b)) :=
        qZ _ _
      have hof2 : ratEq (RatQ.ofInt (qP p t) * RatQ.ofInt (qP p u)) (RatQ.ofInt (qP p t * qP p u)) :=
        qZ _ _
      refine qA (qE (qE hof (qB _)) (qE hof2 (qB _))) ?_
      let A := RatQ.ofInt (qP p a * qP p b)
      let B := RatQ.ofInt (qP p t * qP p u)
      let s1 := sl2Std a b t
      let s2 := sl2Std t u r
      have hre : ratEq ((A * s1) * (B * s2)) ((A * B) * (s1 * s2)) := by
        refine qA (qM A s1 (B * s2)) ?_
        refine qA (qE (qB A) (qF (qM s1 B s2))) ?_
        refine qA (qE (qB A) (qE (qU s1 B) (qB s2))) ?_
        refine qA (qE (qB A) (qM B s1 s2)) ?_
        exact qF (qM A B (s1 * s2))
      refine qA hre ?_
      have hAB : ratEq (A * B) (RatQ.ofInt (qP p a * qP p b * qP p u) * RatQ.ofInt (qP p t)) := by
        dsimp only [A, B]
        refine qA (qZ _ _) ?_
        refine qA ?_ (qF (qZ _ _))
        apply zl
        rw [Int.mul_comm (qP p t) (qP p u), ← Int.mul_assoc]
      refine qA (qE hAB (qB _)) ?_
      refine qA (qM _ _ _) ?_
      refine qA (qE (qB _) (qU _ _)) ?_
      exact qF (qM _ _ _)
    have hcancel_int : ∀ (d : Int) (x y : RatQ), d ≠ 0 →
        ratEq (x * RatQ.ofInt d) (y * RatQ.ofInt d) → ratEq x y := by
      intro d x y hd hxy
      have hx := zS x.num x.denPred d
      have hy := zS y.num y.denPred d
      have hxy' : ratEq (RatQ.mk (x.num * d) x.denPred) (RatQ.mk (y.num * d) y.denPred) :=
        qA (qF hx) (qA hxy hy)
      have h1 : x.num * d * (y.den : Int) = y.num * d * (x.den : Int) := hxy'
      have h2 : (x.num * (y.den : Int) - y.num * (x.den : Int)) * d = 0 := by
        rw [Int.sub_mul]
        have ha : x.num * (y.den : Int) * d = x.num * d * (y.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
        have hb : y.num * (x.den : Int) * d = y.num * d * (x.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (x.den : Int), ← Int.mul_assoc]
        rw [ha, hb, h1]; omega
      cases Int.mul_eq_zero.mp h2 with
      | inl h3 => change x.num * (y.den : Int) = y.num * (x.den : Int); omega
      | inr h4 => exact absurd h4 hd
    have hterm_eq : ∀ m, m < 3 →
        ratEq ((sl2Contraction p i j m * sl2Contraction p m k r +
                sl2Contraction p j k m * sl2Contraction p m i r +
                sl2Contraction p k i m * sl2Contraction p m j r) * RatQ.ofInt (qP p r))
              (RatQ.ofInt (qP p i * qP p j * qP p k) *
               (sl2Std i j m * sl2Std m k r + sl2Std j k m * sl2Std m i r + sl2Std k i m * sl2Std m j r)) := by
      intro m hm
      have hdm_ne : qP p m ≠ 0 := by
        unfold qP; split
        · omega
        · exact hp_pos
      have h1 := hcancel_int (qP p m) _ _ hdm_ne (hmul_eq i j m k hi hj hm hk)
      have h2 := hcancel_int (qP p m) _ _ hdm_ne (hmul_eq j k m i hj hk hm hi)
      have h3 := hcancel_int (qP p m) _ _ hdm_ne (hmul_eq k i m j hk hi hm hj)
      have hc2 : qP p j * qP p k * qP p i = qP p i * qP p j * qP p k := by
        rw [Int.mul_comm _ (qP p i), ← Int.mul_assoc]
      have hc3 : qP p k * qP p i * qP p j = qP p i * qP p j * qP p k := by
        rw [Int.mul_assoc, Int.mul_comm (qP p k)]
      rw [hc2] at h2
      rw [hc3] at h3
      refine qA (qz _ _ _) ?_
      refine qA (qC (qz _ _ _) (qB _)) ?_
      refine qA (qC (qC h1 h2) h3) ?_
      refine qA (qC (qF (qy _ _ _)) (qB _)) ?_
      exact qF (qy _ _ _)
    have hmul0 : ratEq (sumRatQ 3 (fun m =>
        sl2Contraction p i j m * sl2Contraction p m k r +
        sl2Contraction p j k m * sl2Contraction p m i r +
        sl2Contraction p k i m * sl2Contraction p m j r) * RatQ.ofInt (qP p r)) (0 * RatQ.ofInt (qP p r)) := by
      refine qA (zY 3 _ _) ?_
      refine qA (qD hterm_eq) ?_
      refine qA (qF (qn 3 _ _)) ?_
      exact qA (qE (qB _) (sl2Std_jacobi i j k r hi hj hk hr))
        (qA (qI _) (qF (qL _)))
    exact hcancel_int (qP p r) _ 0 hdr_ne hmul0

private lemma areLieIsoQ_sl2Contraction {p : Nat} (hp : IsPrimeNat p) :
    AreLieIsoQ 3 (sl2Contraction p) sl2Std := by
  have hp_pos : 0 < p := by have := hp.1; omega
  let P : MatQ := fun i j => if i == j then RatQ.ofInt (qP p i) else 0
  let Pinv : MatQ := fun i j => if i == j then (if i == 0 then 1 else RatQ.mk 1 (p - 1)) else 0
  have hPinv : IsInvMatQ 3 P := by
    refine ⟨Pinv, ?_, ?_⟩
    · intro i j hi hj
      simp only [matMulQ, matIdQ]
      have hs := qX hi (fun t => P i t * Pinv t j) (fun t _ hne => by
        dsimp only [P]; simp only [beq_false_of_ne (Ne.symm hne), Bool.false_eq_true, ↓reduceIte]
        exact qL _)
      refine qA hs ?_
      dsimp only [P, Pinv, qP]
      by_cases hij : i = j
      · subst hij
        simp only [beq_self_eq_true, ↓reduceIte]
        cases i with
        | zero => simp; exact qc 1
        | succ _ =>
          refine qA (qU _ _) (qA (zS 1 (p - 1) (p : Int)) ?_)
          change (1 * (p : Int)) * 1 = 1 * ((p - 1 + 1 : Nat) : Int)
          omega
      · simp only [beq_self_eq_true, beq_false_of_ne hij, Bool.false_eq_true, ↓reduceIte]
        exact qI _
    · intro i j hi hj
      simp only [matMulQ, matIdQ]
      have hs := qX hi (fun t => Pinv i t * P t j) (fun t _ hne => by
        dsimp only [Pinv]; simp only [beq_false_of_ne (Ne.symm hne), Bool.false_eq_true, ↓reduceIte]
        exact qL _)
      refine qA hs ?_
      dsimp only [P, Pinv, qP]
      by_cases hij : i = j
      · subst hij
        simp only [beq_self_eq_true, ↓reduceIte]
        cases i with
        | zero => simp; exact qc 1
        | succ _ =>
          refine qA (zS 1 (p - 1) (p : Int)) ?_
          change (1 * (p : Int)) * 1 = 1 * ((p - 1 + 1 : Nat) : Int)
          omega
      · simp only [beq_self_eq_true, beq_false_of_ne hij, Bool.false_eq_true, ↓reduceIte]
        exact qI _
  refine ⟨P, hPinv, fun i j r hi hj hr => ?_⟩
  have hL : ratEq (sumRatQ 3 (fun m => sl2Contraction p i j m * P r m))
      (sl2Contraction p i j r * RatQ.ofInt (qP p r)) := by
    have hs := qX hr (fun m => sl2Contraction p i j m * P r m) (fun m _ hne => by
      dsimp only [P]; simp only [beq_false_of_ne (Ne.symm hne), Bool.false_eq_true, ↓reduceIte]
      exact qI _)
    refine qA hs ?_
    dsimp only [P]; simp only [beq_self_eq_true, ↓reduceIte]; exact qB _
  have hR : ratEq (sumRatQ 3 (fun a => sumRatQ 3 (fun b => P a i * P b j * sl2Std a b r)))
      (RatQ.ofInt (qP p i) * RatQ.ofInt (qP p j) * sl2Std i j r) := by
    have hs1 := qX hi (fun a => sumRatQ 3 (fun b => P a i * P b j * sl2Std a b r)) (fun a _ hne => by
      refine qA (qD (g := fun _ => 0) (fun b _ => ?_)) (qa 3)
      dsimp only [P]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact qA (qE (qL _) (qB _)) (qL _))
    refine qA hs1 ?_
    have hs2 := qX hj (fun b => P i i * P b j * sl2Std i b r) (fun b _ hne => by
      dsimp only [P]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact qA (qE (qI _) (qB _)) (qL _))
    refine qA hs2 ?_
    dsimp only [P]; simp only [beq_self_eq_true, ↓reduceIte]; exact qB _
  exact qA hL (qA (zv p i j r hi hj hr) (qF hR))

private lemma ratEq_ofInt_sum3 (a b c d : Int) (h : a + b + c = d) :
    ratEq (0 + RatQ.ofInt a + RatQ.ofInt b + RatQ.ofInt c) (RatQ.ofInt d) := by
  refine qA (qC (qC (qY _) (qB _)) (qB _)) ?_
  refine qA (qC (ratEq_ofInt_add a b) (qB _)) ?_
  exact qA (ratEq_ofInt_add (a + b) c) (zl h)

private lemma det3Q_killing_sl2Contraction (p : Nat) :
    ratEq (det3Q (killingMatrix 3 (sl2Contraction p)))
          (RatQ.ofInt (-128 * (p : Int) * (p : Int) * (p : Int) * (p : Int))) := by
  have hk_eval : ∀ a00 a01 a02 a10 a11 a12 a20 a21 a22 b00 b01 b02 b10 b11 b12 b20 b21 b22 t : Int,
      (a00 * b00 + a01 * b01 + a02 * b02) + (a10 * b10 + a11 * b11 + a12 * b12) +
      (a20 * b20 + a21 * b21 + a22 * b22) = t →
      ratEq (0 + (0 + RatQ.ofInt a00 * RatQ.ofInt b00 + RatQ.ofInt a01 * RatQ.ofInt b01 + RatQ.ofInt a02 * RatQ.ofInt b02)
               + (0 + RatQ.ofInt a10 * RatQ.ofInt b10 + RatQ.ofInt a11 * RatQ.ofInt b11 + RatQ.ofInt a12 * RatQ.ofInt b12)
               + (0 + RatQ.ofInt a20 * RatQ.ofInt b20 + RatQ.ofInt a21 * RatQ.ofInt b21 + RatQ.ofInt a22 * RatQ.ofInt b22))
            (RatQ.ofInt t) := by
    intro a00 a01 a02 a10 a11 a12 a20 a21 a22 b00 b01 b02 b10 b11 b12 b20 b21 b22 t ht
    have hr : ∀ x1 y1 x2 y2 x3 y3 : Int,
        ratEq (0 + RatQ.ofInt x1 * RatQ.ofInt y1 + RatQ.ofInt x2 * RatQ.ofInt y2 + RatQ.ofInt x3 * RatQ.ofInt y3)
              (RatQ.ofInt (x1 * y1 + x2 * y2 + x3 * y3)) := fun x1 y1 x2 y2 x3 y3 =>
      qA
        (qC (qC (qC (qB 0) (qZ x1 y1)) (qZ x2 y2)) (qZ x3 y3))
        (ratEq_ofInt_sum3 _ _ _ _ rfl)
    exact qA
      (qC (qC (qC (qB 0) (hr a00 b00 a01 b01 a02 b02)) (hr a10 b10 a11 b11 a12 b12)) (hr a20 b20 a21 b21 a22 b22))
      (ratEq_ofInt_sum3 _ _ _ _ ht)
  have h00 : ratEq (killingMatrix 3 (sl2Contraction p) 0 0) 0 := by
    dsimp only [killingMatrix, sumRatQ, sl2Contraction]; exact hk_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)
  have h01 : ratEq (killingMatrix 3 (sl2Contraction p) 0 1) (RatQ.ofInt (4 * (p : Int))) := by
    dsimp only [killingMatrix, sumRatQ, sl2Contraction]; exact hk_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)
  have h02 : ratEq (killingMatrix 3 (sl2Contraction p) 0 2) 0 := by
    dsimp only [killingMatrix, sumRatQ, sl2Contraction]; exact hk_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)
  have h10 : ratEq (killingMatrix 3 (sl2Contraction p) 1 0) (RatQ.ofInt (4 * (p : Int))) := by
    dsimp only [killingMatrix, sumRatQ, sl2Contraction]; exact hk_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)
  have h12 : ratEq (killingMatrix 3 (sl2Contraction p) 1 2) 0 := by
    dsimp only [killingMatrix, sumRatQ, sl2Contraction]; exact hk_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)
  have h22 : ratEq (killingMatrix 3 (sl2Contraction p) 2 2) (RatQ.ofInt (8 * (p : Int) * (p : Int))) := by
    dsimp only [killingMatrix, sumRatQ, sl2Contraction]
    refine hk_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
    have h1 : (2 * (p : Int)) * (2 * (p : Int)) = 4 * (p : Int) * (p : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (p : Int) (2 * (p : Int)), ← Int.mul_assoc, ← Int.mul_assoc]; rfl
    have h2 : -(2 * (p : Int)) * -(2 * (p : Int)) = 4 * (p : Int) * (p : Int) := by
      rw [Int.neg_mul_neg]; exact h1
    simp only [Int.mul_zero, Int.add_zero, Int.zero_add, h1, h2]
    rw [Int.mul_assoc 4, ← Int.add_mul, ← Int.mul_assoc]; rfl
  unfold det3Q
  have ht1 : ratEq (killingMatrix 3 (sl2Contraction p) 0 0 *
      (killingMatrix 3 (sl2Contraction p) 1 1 * killingMatrix 3 (sl2Contraction p) 2 2 -
       killingMatrix 3 (sl2Contraction p) 1 2 * killingMatrix 3 (sl2Contraction p) 2 1)) 0 :=
    qA (qE h00 (qB _)) (qL _)
  have ht3 : ratEq (killingMatrix 3 (sl2Contraction p) 0 2 *
      (killingMatrix 3 (sl2Contraction p) 1 0 * killingMatrix 3 (sl2Contraction p) 2 1 -
       killingMatrix 3 (sl2Contraction p) 1 1 * killingMatrix 3 (sl2Contraction p) 2 0)) 0 :=
    qA (qE h02 (qB _)) (qL _)
  have ht2 : ratEq (killingMatrix 3 (sl2Contraction p) 0 1 *
      (killingMatrix 3 (sl2Contraction p) 1 0 * killingMatrix 3 (sl2Contraction p) 2 2 -
       killingMatrix 3 (sl2Contraction p) 1 2 * killingMatrix 3 (sl2Contraction p) 2 0))
      (RatQ.ofInt (128 * (p : Int) * (p : Int) * (p : Int) * (p : Int))) := by
    have hsub : ratEq (killingMatrix 3 (sl2Contraction p) 1 0 * killingMatrix 3 (sl2Contraction p) 2 2 -
        killingMatrix 3 (sl2Contraction p) 1 2 * killingMatrix 3 (sl2Contraction p) 2 0)
        (RatQ.ofInt (4 * (p : Int)) * RatQ.ofInt (8 * (p : Int) * (p : Int))) :=
      qA (qW (qE h10 h22)
        (qA (qE h12 (qB _)) (qL _))) (zL _)
    refine qA (qE h01 hsub) ?_
    refine qA (qE (qB _) (qZ _ _)) ?_
    refine qA (qZ _ _) ?_
    apply zl
    have ha : (4 * (p : Int)) * (8 * (p : Int) * (p : Int)) = 32 * (p : Int) * (p : Int) * (p : Int) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc 4 (p : Int) 8, Int.mul_comm (p : Int) 8, ← Int.mul_assoc 4 8 (p : Int)]; rfl
    rw [ha]
    rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc 4 (p : Int) 32, Int.mul_comm (p : Int) 32, ← Int.mul_assoc 4 32 (p : Int)]; rfl
  refine qA (qC (qW ht1 ht2) ht3) ?_
  refine qA (qJ _) (qA (zk _) ?_)
  apply zl
  rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul]; rfl

private lemma isTwoStepNilpotentMod_sl2Contraction {p : Nat} (hp : IsPrimeNat p) (hp3 : 3 ≤ p) :
    IsTwoStepNilpotentMod p 3 (sl2Contraction p) := by
  have hred2p : redMod p (RatQ.ofInt (2 * (p : Int))) = 0 := by
    rw [zd hp]
    have h1 : Int.emod (2 * (p : Int)) (p : Int) = 0 := Int.mul_emod_left 2 (p : Int)
    rw [h1]; rfl
  have hredm2p : redMod p (RatQ.ofInt (-(2 * (p : Int)))) = 0 := by
    rw [zd hp]
    have h1 : Int.emod (-(2 * (p : Int))) (p : Int) = 0 := by
      have : -(2 * (p : Int)) = (-2) * (p : Int) := by omega
      rw [this]; exact Int.mul_emod_left (-2) (p : Int)
    rw [h1]; rfl
  have hred0 : redMod p 0 = 0 := by
    change redMod p (RatQ.ofInt 0) = 0
    rw [zd hp]; rfl
  have hred_ne2 : ∀ j k m, j < 3 → k < 3 → m < 2 → redMod p (sl2Contraction p j k m) = 0 := by
    intro j k m hj hk hm
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;>
    (dsimp only [sl2Contraction]; first | exact hred2p | exact hredm2p | exact hred0)
  have hred_2 : ∀ i r, i < 3 → r < 3 → redMod p (sl2Contraction p i 2 r) = 0 := by
    intro i r hi hr
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
    (dsimp only [sl2Contraction]; first | exact hred2p | exact hredm2p | exact hred0)
  constructor
  · intro i j k r hi hj hk hr
    simp only [sumMod]
    rw [hred_ne2 j k 0 hj hk (by omega), hred_ne2 j k 1 hj hk (by omega), hred_2 i r hi hr]
    simp
  · refine ⟨0, 1, 2, by omega, by omega, by omega, ?_⟩
    change redMod p (RatQ.ofInt 1) ≠ 0
    rw [zd hp]
    have h1 : Int.emod (1 : Int) (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1]
    simp

private lemma ceMatrix_sl2Contraction_0 (p : Nat) :
    MatEqQ 3 1 (ceMatrix 3 (sl2Contraction p) 0) matZeroQ := by
  intro r c hr hc
  have hc' : c = 0 := by omega
  subst hc'
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
  (dsimp only [ceMatrix, ceEntry, sumPairs, sumRatQ, incTuples, matZeroQ]; exact qJ 0)

private lemma ceMatrix_sl2Contraction_1 (p : Nat) :
    MatEqQ 3 3 (ceMatrix 3 (sl2Contraction p) 1)
      (fun i j =>
        if i == 0 && j == 2 then RatQ.ofInt (-1)
        else if i == 1 && j == 0 then RatQ.ofInt (2 * (p : Int))
        else if i == 2 && j == 1 then RatQ.ofInt (-(2 * (p : Int)))
        else 0) := by
  have heval : ∀ a0 b0 a1 b1 a2 b2 t : Int,
      a0 * b0 + a1 * b1 + a2 * b2 = t →
      ratEq (0 + 0 + (0 + (0 + RatQ.ofInt a0 * RatQ.ofInt b0 + RatQ.ofInt a1 * RatQ.ofInt b1 + RatQ.ofInt a2 * RatQ.ofInt b2)))
            (RatQ.ofInt t) := by
    intro a0 b0 a1 b1 a2 b2 t ht
    refine qA (qC (qJ 0) (qY _)) ?_
    refine qA (qY _) ?_
    refine qA
      (qC (qC (qC (qB 0) (qZ a0 b0)) (qZ a1 b1)) (qZ a2 b2))
      (ratEq_ofInt_sum3 _ _ _ _ ht)
  intro i j hi hj
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
  (dsimp only [ceMatrix, incTuples, List.map, List.append, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, ceEntry, sumPairs, sumRatQ, eraseTwo, List.zipIdx,
    List.filterMap, insertSign, List.contains, List.elem, List.filter, sl2Contraction,
    List.length_cons, List.length_nil];
   exact heval _ _ _ _ _ _ _ (by simp))

private lemma ceMatrix_sl2Contraction_2 (p : Nat) :
    MatEqQ 1 3 (ceMatrix 3 (sl2Contraction p) 2) matZeroQ := by
  have heval : ∀ a0 b0 a1 b1 a2 b2 c0 d0 c1 d1 c2 d2 e0 f0 e1 f1 e2 f2 : Int,
      (a0 * b0 + a1 * b1 + a2 * b2) + (c0 * d0 + c1 * d1 + c2 * d2) + (e0 * f0 + e1 * f1 + e2 * f2) = 0 →
      ratEq (0 + 0
             + (0 + (0 + RatQ.ofInt a0 * RatQ.ofInt b0 + RatQ.ofInt a1 * RatQ.ofInt b1 + RatQ.ofInt a2 * RatQ.ofInt b2))
             + (0 + (0 + RatQ.ofInt c0 * RatQ.ofInt d0 + RatQ.ofInt c1 * RatQ.ofInt d1 + RatQ.ofInt c2 * RatQ.ofInt d2)
                  + (0 + RatQ.ofInt e0 * RatQ.ofInt f0 + RatQ.ofInt e1 * RatQ.ofInt f1 + RatQ.ofInt e2 * RatQ.ofInt f2)))
            0 := by
    intro a0 b0 a1 b1 a2 b2 c0 d0 c1 d1 c2 d2 e0 f0 e1 f1 e2 f2 ht
    have hr : ∀ x0 y0 x1 y1 x2 y2 : Int,
        ratEq (0 + RatQ.ofInt x0 * RatQ.ofInt y0 + RatQ.ofInt x1 * RatQ.ofInt y1 + RatQ.ofInt x2 * RatQ.ofInt y2)
              (RatQ.ofInt (x0 * y0 + x1 * y1 + x2 * y2)) := fun x0 y0 x1 y1 x2 y2 =>
      qA
        (qC (qC (qC (qB 0) (qZ x0 y0)) (qZ x1 y1)) (qZ x2 y2))
        (ratEq_ofInt_sum3 _ _ _ _ rfl)
    have h1 := qA (qY _) (hr a0 b0 a1 b1 a2 b2)
    have h2 := qA (qC (qA (qY _) (hr c0 d0 c1 d1 c2 d2)) (hr e0 f0 e1 f1 e2 f2)) (ratEq_ofInt_add _ _)
    refine qA (qC (qC (qJ 0) h1) h2) ?_
    refine qA (qC (qY _) (qB _)) ?_
    exact qA (ratEq_ofInt_add _ _) (zl (by omega))
  intro i j hi hj
  have hi' : i = 0 := by omega
  subst hi'
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
  (dsimp only [ceMatrix, incTuples, List.map, List.append, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, ceEntry, sumPairs, sumRatQ, eraseTwo, List.zipIdx,
    List.filterMap, insertSign, List.contains, List.elem, List.filter, sl2Contraction, matZeroQ,
    List.length_cons, List.length_nil];
   exact heval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simp; try omega))

private lemma hasSNF_sl2Contraction_0 {p : Nat} (hp : IsPrimeNat p) :
    HasSNF p 3 1 (ceMatrix 3 (sl2Contraction p) 0) 0 (fun _ => 0) := by
  refine ⟨Nat.zero_le 3, Nat.zero_le 1, fun _ _ _ _ => Nat.le_refl 0,
    matIdQ, matIdQ, zC hp 3, zC hp 1, ?_⟩
  refine qG (matEqQ_mul_id 3 1 _) (qG (qj 3 1 _) ?_)
  refine qG (ceMatrix_sl2Contraction_0 p) ?_
  intro i j _ _; simp [matZeroQ, diagPowQ]; exact qB 0

private lemma hasSNF_sl2Contraction_2 {p : Nat} (hp : IsPrimeNat p) :
    HasSNF p 1 3 (ceMatrix 3 (sl2Contraction p) 2) 0 (fun _ => 0) := by
  refine ⟨Nat.zero_le 1, Nat.zero_le 3, fun _ _ _ _ => Nat.le_refl 0,
    matIdQ, matIdQ, zC hp 1, zC hp 3, ?_⟩
  refine qG (matEqQ_mul_id 1 3 _) (qG (qj 1 3 _) ?_)
  refine qG (ceMatrix_sl2Contraction_2 p) ?_
  intro i j _ _; simp [matZeroQ, diagPowQ]; exact qB 0

private lemma hasSNF_sl2Contraction_1 {p : Nat} (hp : IsPrimeNat p) (hp3 : 3 ≤ p) :
    HasSNF p 3 3 (ceMatrix 3 (sl2Contraction p) 1) 3 (fun i => if i == 0 then 0 else 1) := by
  have hp_not_div2 : ¬ (p ∣ 2) := fun ⟨k, hk⟩ => by
    cases k with
    | zero => omega
    | succ k' =>
      have : 3 * (k' + 1) ≤ p * (k' + 1) := Nat.mul_le_mul_right _ hp3
      omega
  have hhalf_loc : IsLocInt p (RatQ.mk 1 1) := hp_not_div2
  let U : MatQ := fun i j =>
    if i == 0 && j == 0 then RatQ.ofInt (-1)
    else if i == 1 && j == 1 then RatQ.mk 1 1
    else if i == 2 && j == 2 then RatQ.mk (-1) 1
    else 0
  let Uinv : MatQ := fun i j =>
    if i == 0 && j == 0 then RatQ.ofInt (-1)
    else if i == 1 && j == 1 then RatQ.ofInt 2
    else if i == 2 && j == 2 then RatQ.ofInt (-2)
    else 0
  let V : MatQ := fun i j =>
    if (i == 2 && j == 0) || (i == 0 && j == 1) || (i == 1 && j == 2) then 1 else 0
  let Vinv : MatQ := fun i j =>
    if (i == 0 && j == 2) || (i == 1 && j == 0) || (i == 2 && j == 1) then 1 else 0
  have hU : IsInvMatLoc p 3 U := by
    refine ⟨?_, Uinv, ?_, ?_, ?_⟩
    · intro i j hi hj
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      (dsimp only [U]; first | exact zF hp _ | exact hhalf_loc)
    · intro i j hi hj
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      (dsimp only [Uinv]; exact zF hp _)
    · intro i j hi hj
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      (unfold ratEq; decide)
    · intro i j hi hj
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      (unfold ratEq; decide)
  have hV : IsInvMatLoc p 3 V := by
    refine ⟨?_, Vinv, ?_, ?_, ?_⟩
    · intro i j hi hj
      dsimp only [V]; split <;> exact zF hp _
    · intro i j hi hj
      dsimp only [Vinv]; split <;> exact zF hp _
    · intro i j hi hj
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      (unfold ratEq; decide)
    · intro i j hi hj
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      (unfold ratEq; decide)
  refine ⟨Nat.le_refl 3, Nat.le_refl 3, ?_, U, V, hU, hV, ?_⟩
  · intro i j hij _
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := by omega
      simp [beq_false_of_ne hi, beq_false_of_ne hj]
  · let M1 : MatQ := fun i j =>
      if i == 0 && j == 2 then RatQ.ofInt (-1)
      else if i == 1 && j == 0 then RatQ.ofInt (2 * (p : Int))
      else if i == 2 && j == 1 then RatQ.ofInt (-(2 * (p : Int)))
      else 0
    have hUM : MatEqQ 3 3 (matMulQ 3 U M1)
        (fun i j =>
          if i == 0 && j == 2 then RatQ.ofInt 1
          else if i == 1 && j == 0 then RatQ.ofInt (p : Int)
          else if i == 2 && j == 1 then RatQ.ofInt (p : Int)
          else 0) := by
      have hsum0 : ∀ x y z : RatQ, ratEq x 0 → ratEq y 0 → ratEq z 0 →
          ratEq (0 + x + y + z) 0 := fun x y z hx hy hz =>
        qA (qC (qC (qC (qB 0) hx) hy) hz)
          (qA (qJ _) (qA (qJ _) (qJ 0)))
      intro i j hi hj
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      all_goals
        dsimp only [matMulQ, sumRatQ, U, M1]
        simp
      · exact hsum0 _ _ _ (qI _) (qL _) (qI _)
      · exact hsum0 _ _ _ (qI _) (qI _) (qL _)
      · exact Eq.refl _
      · refine qA (qC (qC (qC (qB 0) (qL _)) (zS 1 1 (2 * (p : Int)))) (qI _)) ?_
        refine qA (qJ _) (qA (qC (qJ 0) (qB _)) (qA (qY _) ?_))
        change (1 * (2 * (p : Int))) * 1 = (p : Int) * 2
        omega
      · exact hsum0 _ _ _ (qI _) (qI _) (qL _)
      · exact Eq.refl _
      · exact hsum0 _ _ _ (qI _) (qL _) (qI _)
      · refine qA (qC (qC (qC (qB 0) (qL _)) (qL _)) (zS (-1) 1 (-(2 * (p : Int))))) ?_
        refine qA (qC (qC (qJ 0) (qB 0)) (qB _)) ?_
        refine qA (qC (qJ 0) (qB _)) (qA (qY _) ?_)
        change (-1 * -(2 * (p : Int))) * 1 = (p : Int) * 2
        omega
      · exact Eq.refl _
    refine qG (qH (qH (qR 3 3 U) (ceMatrix_sl2Contraction_1 p)) (qR 3 3 V)) ?_
    refine qG (qH hUM (qR 3 3 V)) ?_
    intro i j hi hj
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    (dsimp only [matMulQ, sumRatQ, V, diagPowQ];
     simp;
     first
     | exact Eq.refl _
     | (refine qA (qC (qC (qC (qB 0) (qc _)) (qI _)) (qI _)) ?_
        exact qA (qJ _) (qA (qJ _) (qY _)))
     | (refine qA (qC (qC (qC (qB 0) (qI _)) (qc _)) (qI _)) ?_
        exact qA (qJ _) (qA (qC (qJ 0) (qB _)) (qY _))))

private lemma concrete_witness_sl2Contraction (p : Nat) (hp : IsPrimeNat p) (hp3 : 3 ≤ p) :
    IsLieAlgFamily p 3 (sl2Contraction p) ∧
    AreLieIsoQ 3 (sl2Contraction p) sl2Std ∧
    ratEq (det3Q (killingMatrix 3 (sl2Contraction p))) (RatQ.ofInt (-128 * (p : Int) * (p : Int) * (p : Int) * (p : Int))) ∧
    IsTwoStepNilpotentMod p 3 (sl2Contraction p) ∧
    IsGenericBetti 3 (sl2Contraction p) 0 1 ∧
    IsGenericBetti 3 (sl2Contraction p) 1 0 ∧
    IsGenericBetti 3 (sl2Contraction p) 2 0 ∧
    IsGenericBetti 3 (sl2Contraction p) 3 1 ∧
    IsSpecialBetti p 3 (sl2Contraction p) 0 1 ∧
    IsSpecialBetti p 3 (sl2Contraction p) 1 2 ∧
    IsSpecialBetti p 3 (sl2Contraction p) 2 2 ∧
    IsSpecialBetti p 3 (sl2Contraction p) 3 1 ∧
    IsTorsionJump p 3 (sl2Contraction p) 0 0 ∧
    IsTorsionJump p 3 (sl2Contraction p) 1 2 ∧
    IsTorsionJump p 3 (sl2Contraction p) 2 0 := by
  have hLie := isLieAlgFamily_sl2Contraction hp
  have hsnf0 := hasSNF_sl2Contraction_0 hp
  have hsnf1 := hasSNF_sl2Contraction_1 hp hp3
  have hsnf2 := hasSNF_sl2Contraction_2 hp
  have hsnf3 : HasSNF p 0 1 (ceMatrix 3 (sl2Contraction p) 3) 0 (fun _ => 0) := hasSNF_zero_rows hp _
  have hQ0 : MatRankQ 3 1 (ceMatrix 3 (sl2Contraction p) 0) 0 := zm hp hsnf0
  have hQ1 : MatRankQ 3 3 (ceMatrix 3 (sl2Contraction p) 1) 3 := zm hp hsnf1
  have hQ2 : MatRankQ 1 3 (ceMatrix 3 (sl2Contraction p) 2) 0 := zm hp hsnf2
  have hQ3 : MatRankQ 0 1 (ceMatrix 3 (sl2Contraction p) 3) 0 := zm hp hsnf3
  have hF0 : MatRankFp p 3 1 (redModMat p (ceMatrix 3 (sl2Contraction p) 0)) 0 :=
    zc hp (zG hp hLie 0) hsnf0
  have hF1 : MatRankFp p 3 3 (redModMat p (ceMatrix 3 (sl2Contraction p) 1)) 1 :=
    zc hp (zG hp hLie 1) hsnf1
  have hF2 : MatRankFp p 1 3 (redModMat p (ceMatrix 3 (sl2Contraction p) 2)) 0 :=
    zc hp (zG hp hLie 2) hsnf2
  have hF3 : MatRankFp p 0 1 (redModMat p (ceMatrix 3 (sl2Contraction p) 3)) 0 :=
    zc hp (zG hp hLie 3) hsnf3
  exact ⟨hLie, areLieIsoQ_sl2Contraction hp, det3Q_killing_sl2Contraction p,
    isTwoStepNilpotentMod_sl2Contraction hp hp3,
    ⟨0, 0, rfl, hQ0, rfl⟩,
    ⟨0, 3, hQ0, hQ1, rfl⟩,
    ⟨3, 0, hQ1, hQ2, rfl⟩,
    ⟨0, 0, hQ2, hQ3, rfl⟩,
    ⟨0, 0, rfl, hF0, rfl⟩,
    ⟨0, 1, hF0, hF1, rfl⟩,
    ⟨1, 0, hF1, hF2, rfl⟩,
    ⟨0, 0, hF2, hF3, rfl⟩,
    ⟨0, fun _ => 0, hsnf0, rfl⟩,
    ⟨3, fun i => if i == 0 then 0 else 1, hsnf1, rfl⟩,
    ⟨0, fun _ => 0, hsnf2, rfl⟩⟩

end UCTAndConcreteWitness

end OMA.P_mo_362494

theorem OMA.solution : type_of% @OMA.S_mo_362494.main :=
  ⟨OMA.P_mo_362494.universal_dvr_ce_theorem, OMA.P_mo_362494.concrete_witness_sl2Contraction⟩
