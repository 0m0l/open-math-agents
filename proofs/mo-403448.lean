import OMAStatements.S_mo_403448

namespace OMA.S_mo_403448.D216
open OMA.S_mo_403448

theorem rxB {a b : FreeBraided2Grp.Ob} (h : a = b) (x : FreeBraided2Grp.Aut a) : reidx FreeBraided2Grp.Aut h x = x := by
  subst h; rfl
theorem rxP {a b : FreePicard.Ob} (h : a = b) (x : FreePicard.Aut a) : reidx FreePicard.Aut h x = x := by
  subst h; rfl
theorem rxN {a b : NDisc.Ob} (h : a = b) (x : NDisc.Aut a) : reidx NDisc.Aut h x = x := by
  subst h; rfl
theorem rxZ {a b : ZDisc.Ob} (h : a = b) (x : ZDisc.Aut a) : reidx ZDisc.Aut h x = x := by
  subst h; rfl

theorem catN : IsValidMonoidalGroupoid NDisc ∧ IsBraided NDisc ∧ IsSymmetric NDisc := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;> (repeat intro) <;> rfl

theorem catZ : IsValidMonoidalGroupoid ZDisc ∧ IsBraided ZDisc ∧ IsSymmetric ZDisc ∧ Is2Group ZDisc := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals try ((repeat intro); rfl)
  show ∀ x : Int, ∃ y : Int, x + y = 0
  intro x
  exact ⟨-x, Int.add_right_neg x⟩

theorem catB2G : IsValidMonoidalGroupoid FreeBraided2Grp ∧ IsBraided FreeBraided2Grp ∧
    Is2Group FreeBraided2Grp ∧ ¬ IsSymmetric FreeBraided2Grp := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · show ∀ (x : Int) (f : Int), 0 + f = f; intro x f; omega
  · show ∀ (x : Int) (f : Int), f + 0 = f; intro x f; omega
  · show ∀ (x : Int) (f g h : Int), f + g + h = f + (g + h); intro x f g h; omega
  · show ∀ (x : Int) (f : Int), -f + f = 0; intro x f; omega
  · show ∀ (x : Int) (f : Int), f + -f = 0; intro x f; omega
  · intro x y; rfl
  · show ∀ (x y : Int) (f₁ g₁ f₂ g₂ : Int), (f₁ + g₁) + (f₂ + g₂) = (f₁ + f₂) + (g₁ + g₂)
    intro x y f₁ g₁ f₂ g₂; omega
  · intro x y z f g h; rw [rxB]; revert f g h
    show ∀ (f g h : Int), f + g + h = f + (g + h); intro f g h; omega
  · intro x f; rw [rxB]; revert f; show ∀ f : Int, 0 + f = f; intro f; omega
  · intro x f; rw [rxB]; revert f; show ∀ f : Int, f + 0 = f; intro f; omega
  · intro x y f g; rw [rxB]; revert x y f g
    show ∀ (x y f g : Int), g + f + x * y = x * y + (f + g); intro x y f g; omega
  · intro x y z; rw [rxB, rxB]; revert x y z
    show ∀ x y z : Int, x * (y + z) = (0 + x * z) + (x * y + 0)
    intro x y z; rw [Int.mul_add]; omega
  · intro x y z; rw [rxB, rxB]; revert x y z
    show ∀ x y z : Int, (x + y) * z = (x * z + 0) + (0 + y * z)
    intro x y z; rw [Int.add_mul]; omega
  · show ∀ x : Int, ∃ y : Int, x + y = 0
    intro x; exact ⟨-x, Int.add_right_neg x⟩
  · intro h
    have := h (1 : Int) (1 : Int)
    rw [rxB] at this
    have h2 : (1 : Int) * 1 + 1 * 1 = 0 := this
    omega

theorem xorParity (a b : Int) :
    decide ((a + b) % 2 ≠ 0) = xor (decide (a % 2 ≠ 0)) (decide (b % 2 ≠ 0)) := by
  rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha | ha <;>
  rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb | hb <;>
  simp [Int.add_emod, ha, hb]

theorem catP : IsValidMonoidalGroupoid FreePicard ∧ IsBraided FreePicard ∧
      IsSymmetric FreePicard ∧ Is2Group FreePicard ∧
      FreePicard.braid (1 : Int) (1 : Int) ≠ FreePicard.id (FreePicard.addOb (1 : Int) (1 : Int)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x f; cases f <;> rfl
  · intro x f; cases f <;> rfl
  · intro x f g h; cases f <;> cases g <;> cases h <;> rfl
  · intro x f; cases f <;> rfl
  · intro x f; cases f <;> rfl
  · intro x y; rfl
  · intro x y f₁ g₁ f₂ g₂; cases f₁ <;> cases g₁ <;> cases f₂ <;> cases g₂ <;> rfl
  · intro x y z f g h; rw [rxP]; cases f <;> cases g <;> cases h <;> rfl
  · intro x f; rw [rxP]; cases f <;> rfl
  · intro x f; rw [rxP]; cases f <;> rfl
  · intro x y f g; rw [rxP]; revert x y f g
    show ∀ (x y : Int) (f g : Bool), xor (xor g f) (decide ((x * y) % 2 ≠ 0)) =
      xor (decide ((x * y) % 2 ≠ 0)) (xor f g)
    intro x y f g
    cases f <;> cases g <;> cases (decide ((x * y) % 2 ≠ 0)) <;> rfl
  · intro x y z; rw [rxP, rxP]; revert x y z
    show ∀ x y z : Int, decide ((x * (y + z)) % 2 ≠ 0) =
      xor (xor false (decide ((x * z) % 2 ≠ 0))) (xor (decide ((x * y) % 2 ≠ 0)) false)
    intro x y z
    rw [Int.mul_add, xorParity]
    cases decide ((x * z) % 2 ≠ 0) <;> cases decide ((x * y) % 2 ≠ 0) <;> rfl
  · intro x y z; rw [rxP, rxP]; revert x y z
    show ∀ x y z : Int, decide (((x + y) * z) % 2 ≠ 0) =
      xor (xor (decide ((x * z) % 2 ≠ 0)) false) (xor false (decide ((y * z) % 2 ≠ 0)))
    intro x y z
    rw [Int.add_mul, xorParity]
    cases decide ((x * z) % 2 ≠ 0) <;> cases decide ((y * z) % 2 ≠ 0) <;> rfl
  · intro x y; rw [rxP]; revert x y
    show ∀ x y : Int, xor (decide ((y * x) % 2 ≠ 0)) (decide ((x * y) % 2 ≠ 0)) = false
    intro x y
    rw [Int.mul_comm y x]
    cases decide ((x * y) % 2 ≠ 0) <;> rfl
  · show ∀ x : Int, ∃ y : Int, x + y = 0
    intro x; exact ⟨-x, Int.add_right_neg x⟩
  · show decide (((1 : Int) * 1) % 2 ≠ 0) ≠ false
    decide

end OMA.S_mo_403448.D216

namespace OMA.S_mo_403448.D216
open OMA.S_mo_403448

section ring
variable (k : CommRing)

theorem r_add_zero (a : k.Carrier) : k.add a k.zero = a := by rw [k.add_comm, k.zero_add]

theorem r_mul_zero (x : k.Carrier) : k.mul x k.zero = k.zero := by
  have h1 : k.add (k.mul x k.zero) (k.mul x k.zero) = k.mul x k.zero := by
    rw [← k.left_distrib, k.zero_add]
  have h2 := congrArg (k.add (k.neg (k.mul x k.zero))) h1
  rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h2
  exact h2

theorem r_mul_one (x : k.Carrier) : k.mul x k.one = x := by rw [k.mul_comm, k.one_mul]

theorem r_neg_mul (x y : k.Carrier) : k.mul (k.neg x) y = k.neg (k.mul x y) := by
  have h1 : k.add (k.mul (k.neg x) y) (k.mul x y) = k.zero := by
    rw [k.mul_comm (k.neg x) y, k.mul_comm x y, ← k.left_distrib, k.add_left_neg, r_mul_zero]
  have h2 := congrArg (fun t => k.add t (k.neg (k.mul x y))) h1
  rw [k.add_assoc, k.add_comm (k.mul x y), k.add_left_neg, r_add_zero, k.zero_add] at h2
  exact h2

theorem r_neg_neg (x : k.Carrier) : k.neg (k.neg x) = x := by
  have h1 := congrArg (fun t => k.add t x) (k.add_left_neg (k.neg x))
  rw [k.add_assoc, k.add_left_neg, r_add_zero, k.zero_add] at h1
  exact h1

theorem npow_add (x : k.Carrier) (a b : Nat) : npow k x (a + b) = k.mul (npow k x a) (npow k x b) := by
  induction a with
  | zero => rw [Nat.zero_add]; exact (k.one_mul _).symm
  | succ a ih =>
    rw [Nat.succ_add]
    show k.mul x (npow k x (a + b)) = k.mul (k.mul x (npow k x a)) (npow k x b)
    rw [ih, k.mul_assoc]

theorem npow_one_eq (n : Nat) : npow k k.one n = k.one := by
  induction n with
  | zero => rfl
  | succ n ih => show k.mul k.one (npow k k.one n) = k.one; rw [ih, k.one_mul]

theorem zpow_unitOne (t : Int) : zpow k (unitOne k) t = k.one := by
  cases t with
  | ofNat n => exact npow_one_eq k n
  | negSucc n => exact npow_one_eq k (n + 1)

theorem npow_negone (n : Nat) :
    npow k (k.neg k.one) n = if n % 2 = 0 then k.one else k.neg k.one := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show k.mul (k.neg k.one) (npow k (k.neg k.one) n) = _
    rw [ih]
    by_cases h : n % 2 = 0
    · rw [if_pos h, if_neg (by omega), r_mul_one]
    · rw [if_neg h, if_pos (by omega), r_neg_mul, k.one_mul, r_neg_neg]

theorem zpow_unitNegOne (t : Int) :
    zpow k (unitNegOne k) t = if t % 2 = 0 then k.one else k.neg k.one := by
  cases t with
  | ofNat n =>
    show npow k (k.neg k.one) n = _
    rw [npow_negone]
    by_cases h : n % 2 = 0
    · rw [if_pos h, if_pos (by simp only [Int.ofNat_eq_natCast]; omega)]
    · rw [if_neg h, if_neg (by simp only [Int.ofNat_eq_natCast]; omega)]
  | negSucc n =>
    show npow k (k.neg k.one) (n + 1) = _
    rw [npow_negone]
    by_cases h : (n + 1) % 2 = 0
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

theorem zpow_sq (q : UnitElem k) (t : Int) :
    k.mul (zpow k q t) (zpow k q t) = zpow k q (2 * t) := by
  cases t with
  | ofNat n =>
    have e : (2 : Int) * Int.ofNat n = Int.ofNat (n + n) := by simp only [Int.ofNat_eq_natCast]; omega
    rw [e]
    exact (npow_add k q.val n n).symm
  | negSucc n =>
    have e : (2 : Int) * Int.negSucc n = Int.negSucc (n + n + 1) := by omega
    rw [e]
    show k.mul (npow k q.inv (n + 1)) (npow k q.inv (n + 1)) = npow k q.inv (n + n + 1 + 1)
    rw [← npow_add]
    congr 1
    omega

end ring

section kmod
variable {k : CommRing} (M : KMod k)

theorem m_add_zero (x : M.Carrier) : M.add x M.zero = x := by rw [M.add_comm, M.zero_add]
theorem m_add_right_neg (x : M.Carrier) : M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

theorem m_zero_smul (x : M.Carrier) : M.smul k.zero x = M.zero := by
  have h1 : M.add (M.smul k.zero x) (M.smul k.zero x) = M.smul k.zero x := by
    rw [← M.add_smul, k.zero_add]
  have h2 := congrArg (M.add (M.neg (M.smul k.zero x))) h1
  rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2

theorem m_negone_smul (x : M.Carrier) : M.smul (k.neg k.one) x = M.neg x := by
  have h1 : M.add (M.smul (k.neg k.one) x) x = M.zero := by
    have := M.add_smul (k.neg k.one) k.one x
    rw [k.add_left_neg, m_zero_smul, M.one_smul] at this
    exact this.symm
  have h2 := congrArg (fun t => M.add t (M.neg x)) h1
  rw [M.add_assoc, m_add_right_neg, m_add_zero, M.zero_add] at h2
  exact h2

end kmod

theorem reidx_back {ι : Type} (F : ι → Type) {a b : ι} (h1 : a = b) (h2 : b = a) (x : F a) :
    reidx F h2 (reidx F h1 x) = x := by subst h1; rfl

theorem reidx_smul {k : CommRing} (A : ZGradedAlg k) {a b : Int} (h : a = b) (r : k.Carrier)
    (x : (A.deg a).Carrier) :
    reidx (fun d => (A.deg d).Carrier) h ((A.deg a).smul r x) =
      (A.deg b).smul r (reidx (fun d => (A.deg d).Carrier) h x) := by subst h; rfl

theorem g_one (k : CommRing) (A : ZGradedAlg k) :
    (IsBraided2GrpComm (unitOne k) A ↔ IsOrdinaryGradedComm A) := by
  constructor
  · intro h m n a b
    rw [h a b, zpow_unitOne, (A.deg _).one_smul]
  · intro h m n a b
    rw [h a b, zpow_unitOne, (A.deg _).one_smul]

theorem g_negone (k : CommRing) (A : ZGradedAlg k) :
    (IsBraided2GrpComm (unitNegOne k) A ↔ IsSuperGradedComm A) := by
  constructor
  · intro h m n a b
    rw [h a b, zpow_unitNegOne]
    by_cases hp : (m * n) % 2 = 0
    · rw [if_pos hp, if_pos hp, (A.deg _).one_smul]
    · rw [if_neg hp, if_neg hp, m_negone_smul]
  · intro h m n a b
    rw [h a b, zpow_unitNegOne]
    by_cases hp : (m * n) % 2 = 0
    · rw [if_pos hp, if_pos hp, (A.deg _).one_smul]
    · rw [if_neg hp, if_neg hp, m_negone_smul]

theorem g_obstr (k : CommRing) (q : UnitElem k) (A : ZGradedAlg k) :
    IsBraided2GrpComm q A →
      ∀ (m n : Int) (a : (A.deg m).Carrier) (b : (A.deg n).Carrier),
        (A.deg (m + n)).smul (k.add (zpow k q (2 * (m * n))) (k.neg k.one)) (A.mul a b) =
          (A.deg (m + n)).zero := by
  intro h m n a b
  have h1 := h a b
  have h2 := h b a
  have key : A.mul a b = (A.deg (m + n)).smul (zpow k q (2 * (m * n))) (A.mul a b) := by
    have e := congrArg (reidx (fun d => (A.deg d).Carrier) (Int.add_comm n m)) h1
    rw [reidx_back, reidx_smul, h2, ← (A.deg (m + n)).mul_smul, Int.mul_comm n m, zpow_sq] at e
    exact e
  rw [(A.deg _).add_smul, ← key, m_negone_smul, m_add_right_neg]

theorem int_unit_cases : ∀ v w : Int, v * w = 1 → (v = 1 ∧ w = 1) ∨ (v = -1 ∧ w = -1) := by
  intro v w h'
  have hn : v.natAbs * w.natAbs = 1 := by rw [← Int.natAbs_mul, h']; rfl
  have hv : v.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right hn
  have hw : w.natAbs = 1 := Nat.eq_one_of_mul_eq_one_left hn
  rcases Int.natAbs_eq v with e | e <;> rcases Int.natAbs_eq w with f | f <;>
    rw [hv] at e <;> rw [hw] at f <;> subst e <;> subst f
  · exact Or.inl ⟨rfl, rfl⟩
  · exact absurd h' (by decide)
  · exact absurd h' (by decide)
  · exact Or.inr ⟨rfl, rfl⟩

theorem unit_int (q : UnitElem intCommRing) : q = unitOne intCommRing ∨ q = unitNegOne intCommRing := by
  cases q with
  | mk v w h =>
    rcases int_unit_cases v w h with ⟨e, f⟩ | ⟨e, f⟩
    · subst e; subst f; exact Or.inl rfl
    · subst e; subst f; exact Or.inr rfl

theorem g_collapse (q : UnitElem intCommRing) (A : ZGradedAlg intCommRing) :
    IsBraided2GrpComm q A → IsOrdinaryGradedComm A ∨ IsSuperGradedComm A := by
  intro h
  rcases unit_int q with e | e <;> subst e
  · exact Or.inl ((g_one intCommRing A).1 h)
  · exact Or.inr ((g_negone intCommRing A).1 h)

end OMA.S_mo_403448.D216

namespace OMA.S_mo_403448.D216
open OMA.S_mo_403448

theorem rx_lost {u v : Int} (h : u = v) (x : Fin 5) :
    reidx (fun d => (lostGradedRingZMod5.deg d).Carrier) h (optZMod5OfFin5 (b := inDeg0123 u) x) =
      optZMod5OfFin5 (b := inDeg0123 v) x := by subst h; rfl

theorem smul_of (c : Bool) (r y : Fin 5) :
    (optZMod5Mod c).smul r (optZMod5OfFin5 (b := c) y) = optZMod5OfFin5 (b := c) (zmod5CommRing.mul r y) := by
  cases c <;> rfl

theorem to_false {c : Bool} (hc : c = false) (x : (optZMod5Mod c).Carrier) :
    optZMod5ToFin5 x = zmod5CommRing.zero := by subst hc; rfl

theorem z5_zm (x : zmod5CommRing.Carrier) : zmod5CommRing.mul zmod5CommRing.zero x = zmod5CommRing.zero := by
  cases x; apply Fin.ext; dsimp [zmod5CommRing]; omega
theorem z5_mz (x : zmod5CommRing.Carrier) : zmod5CommRing.mul x zmod5CommRing.zero = zmod5CommRing.zero := by
  rw [zmod5CommRing.mul_comm, z5_zm]

theorem deg_mem (d : Int) (hd : inDeg0123 d = true) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
  unfold inDeg0123 at hd
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
  omega

theorem lost_braided : IsBraided2GrpComm zmod5Unit2 lostGradedRingZMod5 := by
  intro m n a b
  show reidx (fun d => (lostGradedRingZMod5.deg d).Carrier) (Int.add_comm m n)
      (optZMod5OfFin5 (b := inDeg0123 (m + n))
        (zmod5CommRing.mul (zmod5MulCoeff m n)
          (zmod5CommRing.mul (optZMod5ToFin5 a) (optZMod5ToFin5 b)))) =
    (optZMod5Mod (inDeg0123 (n + m))).smul (zpow zmod5CommRing zmod5Unit2 (m * n))
      (optZMod5OfFin5 (b := inDeg0123 (n + m))
        (zmod5CommRing.mul (zmod5MulCoeff n m)
          (zmod5CommRing.mul (optZMod5ToFin5 b) (optZMod5ToFin5 a))))
  refine (rx_lost (Int.add_comm m n) _).trans ?_
  refine Eq.trans ?_ (smul_of (inDeg0123 (n + m)) _ _).symm
  refine congrArg (optZMod5OfFin5 (b := inDeg0123 (n + m))) ?_
  rcases Bool.eq_false_or_eq_true (inDeg0123 m) with ha | ha
  · rcases Bool.eq_false_or_eq_true (inDeg0123 n) with hb | hb
    · have hc : zmod5MulCoeff m n =
          zmod5CommRing.mul (zpow zmod5CommRing zmod5Unit2 (m * n)) (zmod5MulCoeff n m) := by
        rcases deg_mem m ha with rfl | rfl | rfl | rfl <;>
        rcases deg_mem n hb with rfl | rfl | rfl | rfl <;> rfl
      rw [hc, zmod5CommRing.mul_comm (optZMod5ToFin5 b) (optZMod5ToFin5 a), zmod5CommRing.mul_assoc]
    · rw [to_false hb b, z5_mz, z5_mz, z5_zm, z5_mz, z5_mz]
  · rw [to_false ha a, z5_zm, z5_mz, z5_mz, z5_mz, z5_mz]

theorem lost_not_ord : ¬ IsOrdinaryGradedComm lostGradedRingZMod5 := by
  intro h
  have h1 := h (m := 2) (n := 1) (show (lostGradedRingZMod5.deg 2).Carrier from (⟨1, by decide⟩ : Fin 5))
    (show (lostGradedRingZMod5.deg 1).Carrier from (⟨1, by decide⟩ : Fin 5))
  have h2 : reidx (fun d => (lostGradedRingZMod5.deg d).Carrier) (Int.add_comm 2 1)
      (optZMod5OfFin5 (b := inDeg0123 (2 + 1)) (⟨1, by decide⟩ : Fin 5)) =
      optZMod5OfFin5 (b := inDeg0123 (1 + 2)) (⟨4, by decide⟩ : Fin 5) := h1
  rw [rx_lost] at h2
  have h3 : (⟨1, by decide⟩ : Fin 5) = ⟨4, by decide⟩ := h2
  exact absurd h3 (by decide)

theorem lost_not_super : ¬ IsSuperGradedComm lostGradedRingZMod5 := by
  intro h
  have h1 := h (m := 2) (n := 1) (show (lostGradedRingZMod5.deg 2).Carrier from (⟨1, by decide⟩ : Fin 5))
    (show (lostGradedRingZMod5.deg 1).Carrier from (⟨1, by decide⟩ : Fin 5))
  have h2 : reidx (fun d => (lostGradedRingZMod5.deg d).Carrier) (Int.add_comm 2 1)
      (optZMod5OfFin5 (b := inDeg0123 (2 + 1)) (⟨1, by decide⟩ : Fin 5)) =
      optZMod5OfFin5 (b := inDeg0123 (1 + 2)) (⟨4, by decide⟩ : Fin 5) := h1
  rw [rx_lost] at h2
  have h3 : (⟨1, by decide⟩ : Fin 5) = ⟨4, by decide⟩ := h2
  exact absurd h3 (by decide)

end OMA.S_mo_403448.D216

namespace OMA.S_mo_403448.D216
open OMA.S_mo_403448

section grp
variable (G : AbGrp)

theorem g_add_zero (a : G.Carrier) : G.add a G.zero = a := by rw [G.add_comm, G.zero_add]
theorem g_add_right_neg (a : G.Carrier) : G.add a (G.neg a) = G.zero := by rw [G.add_comm, G.add_left_neg]
theorem g_cancel {a b c : G.Carrier} (h : G.add a b = G.add a c) : b = c := by
  have := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at this
  exact this
theorem g_neg_eq {a b : G.Carrier} (h : G.add a b = G.zero) : G.neg a = b := by
  apply g_cancel G (a := a)
  rw [g_add_right_neg, h]
theorem g_neg_add (a b : G.Carrier) : G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply g_neg_eq
  rw [G.add_assoc, G.add_comm (G.neg a), ← G.add_assoc b, g_add_right_neg, G.zero_add, g_add_right_neg]

def nsm (x : G.Carrier) : Nat → G.Carrier
  | 0 => G.zero
  | n + 1 => G.add (nsm x n) x

def zsm (x : G.Carrier) : Int → G.Carrier
  | Int.ofNat n => nsm G x n
  | Int.negSucc n => G.neg (nsm G x (n + 1))

theorem zsm_succ (x : G.Carrier) (t : Int) : zsm G x (t + 1) = G.add (zsm G x t) x := by
  cases t with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      show zsm G x 0 = G.add (G.neg (G.add G.zero x)) x
      rw [G.zero_add, G.add_left_neg]; rfl
    | succ k =>
      have e : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [e]
      show G.neg (nsm G x (k + 1)) = G.add (G.neg (G.add (nsm G x (k + 1)) x)) x
      rw [g_neg_add, G.add_assoc, G.add_left_neg, g_add_zero]

theorem zsm_pred (x : G.Carrier) (t : Int) : zsm G x (t - 1) = G.add (zsm G x t) (G.neg x) := by
  have h := zsm_succ G x (t - 1)
  rw [Int.sub_add_cancel] at h
  rw [h, G.add_assoc, g_add_right_neg, g_add_zero]

theorem zsm_zero (x : G.Carrier) : zsm G x 0 = G.zero := rfl

theorem zsm_one (x : G.Carrier) : zsm G x 1 = x := by
  show G.add G.zero x = x
  rw [G.zero_add]

theorem zsm_add (x : G.Carrier) (s t : Int) : zsm G x (s + t) = G.add (zsm G x s) (zsm G x t) := by
  cases t with
  | ofNat k =>
    induction k with
    | zero => show zsm G x (s + 0) = G.add (zsm G x s) G.zero; rw [Int.add_zero, g_add_zero]
    | succ k ih =>
      have e : s + Int.ofNat (k + 1) = (s + Int.ofNat k) + 1 := by simp only [Int.ofNat_eq_natCast]; omega
      rw [e, zsm_succ, ih, G.add_assoc]
      rfl
  | negSucc k =>
    induction k with
    | zero =>
      have e : s + Int.negSucc 0 = s - 1 := by omega
      rw [e, zsm_pred]
      show _ = G.add (zsm G x s) (G.neg (G.add G.zero x))
      rw [G.zero_add]
    | succ k ih =>
      have e : s + Int.negSucc (k + 1) = (s + Int.negSucc k) - 1 := by omega
      have e2 : Int.negSucc (k + 1) = Int.negSucc k - 1 := by omega
      rw [e, zsm_pred, ih, e2, zsm_pred, G.add_assoc]

/-- additive maps commute with integer multiples -/
theorem hom_zero (H : AbGrp) (φ : G.Carrier → H.Carrier) (hφ : ∀ a b, φ (G.add a b) = H.add (φ a) (φ b)) :
    φ G.zero = H.zero := by
  have h := hφ G.zero G.zero
  rw [G.zero_add] at h
  apply g_cancel H (a := φ G.zero)
  rw [← h, g_add_zero]

theorem hom_neg (H : AbGrp) (φ : G.Carrier → H.Carrier) (hφ : ∀ a b, φ (G.add a b) = H.add (φ a) (φ b))
    (a : G.Carrier) : φ (G.neg a) = H.neg (φ a) := by
  apply Eq.symm
  apply g_neg_eq
  rw [← hφ, g_add_right_neg, hom_zero G H φ hφ]

theorem hom_nsm (H : AbGrp) (φ : G.Carrier → H.Carrier) (hφ : ∀ a b, φ (G.add a b) = H.add (φ a) (φ b))
    (x : G.Carrier) (n : Nat) : φ (nsm G x n) = nsm H (φ x) n := by
  induction n with
  | zero => exact hom_zero G H φ hφ
  | succ n ih => show φ (G.add _ _) = H.add _ _; rw [hφ, ih]

theorem hom_zsm (H : AbGrp) (φ : G.Carrier → H.Carrier) (hφ : ∀ a b, φ (G.add a b) = H.add (φ a) (φ b))
    (x : G.Carrier) (t : Int) : φ (zsm G x t) = zsm H (φ x) t := by
  cases t with
  | ofNat n => exact hom_nsm G H φ hφ x n
  | negSucc n =>
    show φ (G.neg _) = H.neg _
    rw [hom_neg G H φ hφ, hom_nsm G H φ hφ]

end grp

abbrev intGrp : AbGrp :=
  { Carrier := Int, zero := 0, add := Int.add, neg := Int.neg
    add_assoc := Int.add_assoc, zero_add := Int.zero_add
    add_comm := Int.add_comm, add_left_neg := Int.add_left_neg }

theorem zsm_int (t : Int) : zsm intGrp (1 : Int) t = t := by
  have hn : ∀ n : Nat, nsm intGrp (1 : Int) n = (n : Int) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show Int.add (nsm intGrp 1 n) 1 = _
      rw [ih]; show (n : Int) + 1 = _; omega
  cases t with
  | ofNat n => exact hn n
  | negSucc n =>
    show Int.neg (nsm intGrp 1 (n + 1)) = _
    rw [hn]; show -((n + 1 : Nat) : Int) = _; omega

theorem zsm_mul (G : AbGrp) (x : G.Carrier) (m n : Int) : zsm G x (m * n) = zsm G (zsm G x n) m := by
  have hφ : ∀ a b : Int, zsm G x ((a + b) * n) = G.add (zsm G x (a * n)) (zsm G x (b * n)) := by
    intro a b
    rw [Int.add_mul, zsm_add]
  have := hom_zsm intGrp G (fun a : Int => zsm G x (a * n)) hφ (1 : Int) m
  have e : zsm intGrp (1 : Int) m * n = m * n := by rw [zsm_int]
  have e1 : (1 : Int) * n = n := Int.one_mul n
  simp only [e, e1] at this
  exact this

theorem braid_l (G : Braided2Grp) (y : G.pi0.Carrier) (x : G.pi0.Carrier) (t : Int) :
    G.braid (zsm G.pi0 x t) y = zsm G.pi1 (G.braid x y) t :=
  hom_zsm G.pi0 G.pi1 (fun u => G.braid u y) (fun a b => G.braid_add_left a b y) x t

theorem braid_r (G : Braided2Grp) (x : G.pi0.Carrier) (y : G.pi0.Carrier) (t : Int) :
    G.braid x (zsm G.pi0 y t) = zsm G.pi1 (G.braid x y) t :=
  hom_zsm G.pi0 G.pi1 (fun u => G.braid x u) (fun a b => G.braid_add_right x a b) y t

theorem braid_zz (G : Braided2Grp) (x : G.pi0.Carrier) (a b : Int) :
    G.braid (zsm G.pi0 x a) (zsm G.pi0 x b) = zsm G.pi1 (G.braid x x) (a * b) := by
  rw [braid_l, braid_r, zsm_mul]

def invB (G : Braided2Grp) (x : G.pi0.Carrier) : Braided2GrpHom freeBraided2GrpObj G where
  f0 := fun t => zsm G.pi0 x t
  f1 := fun t => zsm G.pi1 (G.braid x x) t
  f0_add := fun a b => zsm_add G.pi0 x a b
  f1_add := fun a b => zsm_add G.pi1 _ a b
  map_braid := fun a b => (braid_zz G x a b).symm

theorem univ_B2G : ∀ G : Braided2Grp,
    ∃ inv : G.pi0.Carrier → Braided2GrpHom freeBraided2GrpObj G,
      (∀ x, (inv x).f0 (1 : Int) = x) ∧
      (∀ φ : Braided2GrpHom freeBraided2GrpObj G, Braided2GrpHom.Eqv (inv (φ.f0 (1 : Int))) φ) := by
  intro G
  refine ⟨invB G, fun x => zsm_one G.pi0 x, fun φ => ⟨fun a => ?_, fun t => ?_⟩⟩
  · show zsm G.pi0 (φ.f0 (1 : Int)) a = φ.f0 a
    have := hom_zsm intGrp G.pi0 φ.f0 φ.f0_add (1 : Int) a
    exact this.symm.trans (congrArg φ.f0 (zsm_int a))
  · show zsm G.pi1 (G.braid (φ.f0 (1 : Int)) (φ.f0 (1 : Int))) t = φ.f1 t
    have h1 : φ.f1 (1 : Int) = G.braid (φ.f0 (1 : Int)) (φ.f0 (1 : Int)) := φ.map_braid (1 : Int) (1 : Int)
    have := hom_zsm intGrp G.pi1 φ.f1 φ.f1_add (1 : Int) t
    rw [← h1]
    exact this.symm.trans (congrArg φ.f1 (zsm_int t))

theorem zsm_two_torsion (G : AbGrp) (c : G.Carrier) (hc : G.add c c = G.zero) (t : Int) :
    zsm G c t = if t % 2 = 0 then G.zero else c := by
  have e : t = t % 2 + (t / 2 + t / 2) := by omega
  have h2 : ∀ s : Int, zsm G c (s + s) = G.zero := by
    intro s
    rw [zsm_add]
    have : zsm G c (s + s) = zsm G (zsm G c 2) s := by
      rw [← zsm_mul]; congr 1; omega
    have h22 : zsm G c 2 = G.zero := by
      show G.add (G.add G.zero c) c = G.zero
      rw [G.zero_add, hc]
    rw [← zsm_add, this, h22]
    have hz : ∀ u : Int, zsm G G.zero u = G.zero := by
      intro u
      have hφ : ∀ a b : G.Carrier, (fun _ : G.Carrier => G.zero) (G.add a b) =
          G.add ((fun _ : G.Carrier => G.zero) a) ((fun _ : G.Carrier => G.zero) b) := by
        intro a b; exact (G.zero_add G.zero).symm
      have := hom_zsm G G (fun _ => G.zero) hφ G.zero u
      exact this.symm
    exact hz s
  rw [e, zsm_add, h2, g_add_zero]
  rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h | h
  · rw [h, if_pos (by omega)]; rfl
  · rw [h, if_neg (by omega)]; exact zsm_one G c

def invP (G : Braided2Grp) (hG : IsSymmetric2Grp G) (x : G.pi0.Carrier) :
    Braided2GrpHom freePicardObj G where
  f0 := fun t => zsm G.pi0 x t
  f1 := fun b => cond b (G.braid x x) G.pi1.zero
  f0_add := fun a b => zsm_add G.pi0 x a b
  f1_add := fun a b => by
    cases a <;> cases b
    · exact (G.pi1.zero_add _).symm
    · exact (G.pi1.zero_add _).symm
    · exact (g_add_zero G.pi1 _).symm
    · exact (hG x x).symm
  map_braid := by
    show ∀ a b : Int, cond (decide ((a * b) % 2 ≠ 0)) (G.braid x x) G.pi1.zero =
      G.braid (zsm G.pi0 x a) (zsm G.pi0 x b)
    intro a b
    rw [braid_zz, zsm_two_torsion G.pi1 _ (hG x x)]
    by_cases h : (a * b) % 2 = 0
    · rw [if_pos h]; simp [h]
    · rw [if_neg h]; simp [h]

theorem univ_Pic : ∀ G : Braided2Grp, IsSymmetric2Grp G →
    ∃ inv : G.pi0.Carrier → Braided2GrpHom freePicardObj G,
      (∀ x, (inv x).f0 (1 : Int) = x) ∧
      (∀ φ : Braided2GrpHom freePicardObj G, Braided2GrpHom.Eqv (inv (φ.f0 (1 : Int))) φ) := by
  intro G hG
  refine ⟨invP G hG, fun x => zsm_one G.pi0 x, fun φ => ⟨fun a => ?_, fun t => ?_⟩⟩
  · show zsm G.pi0 (φ.f0 (1 : Int)) a = φ.f0 a
    have := hom_zsm intGrp G.pi0 φ.f0 φ.f0_add (1 : Int) a
    exact this.symm.trans (congrArg φ.f0 (zsm_int a))
  · show cond t (G.braid (φ.f0 (1 : Int)) (φ.f0 (1 : Int))) G.pi1.zero = φ.f1 t
    cases t
    · show G.pi1.zero = φ.f1 false
      have h := φ.f1_add false false
      have h0 : φ.f1 false = G.pi1.add (φ.f1 false) (φ.f1 false) := h
      apply g_cancel G.pi1 (a := φ.f1 false)
      rw [g_add_zero]
      exact h0
    · show G.braid (φ.f0 (1 : Int)) (φ.f0 (1 : Int)) = φ.f1 true
      exact (φ.map_braid (1 : Int) (1 : Int)).symm

end OMA.S_mo_403448.D216

namespace OMA.S_mo_403448.D216
open OMA.S_mo_403448

abbrev RW := List (Nat × Bool)

def mkw (n : Nat) (l : RW) : BraidWord n :=
  l.filterMap (fun q => if h : q.1 < n - 1 then some (⟨q.1, h⟩, q.2) else none)

def vals {n : Nat} (w : BraidWord n) : RW := w.map (fun p => (p.1.val, p.2))

theorem mkw_append (n : Nat) (l1 l2 : RW) : mkw n (l1 ++ l2) = mkw n l1 ++ mkw n l2 := by
  unfold mkw; rw [List.filterMap_append]

theorem mkw_vals {n : Nat} (w : BraidWord n) : mkw n (vals w) = w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    show mkw n ((p.1.val, p.2) :: vals w) = p :: w
    unfold mkw at ih ⊢
    rw [List.filterMap_cons, dif_pos p.1.isLt, ih]

theorem vals_inj {n : Nat} {w1 w2 : BraidWord n} (h : vals w1 = vals w2) : w1 = w2 := by
  rw [← mkw_vals w1, ← mkw_vals w2, h]

theorem vals_append {n : Nat} (u v : BraidWord n) : vals (u ++ v) = vals u ++ vals v := by
  unfold vals; rw [List.map_append]

/-- raw relation -/
def RR (n : Nat) (l1 l2 : RW) : Prop := BraidRel n (mkw n l1) (mkw n l2)

theorem RR.rfl' {n : Nat} (l : RW) : RR n l l := BraidRel.refl _
theorem RR.symm' {n : Nat} {l1 l2 : RW} (h : RR n l1 l2) : RR n l2 l1 := BraidRel.symm h
theorem RR.tr {n : Nat} {l1 l2 l3 : RW} (h1 : RR n l1 l2) (h2 : RR n l2 l3) : RR n l1 l3 :=
  BraidRel.trans h1 h2
theorem RR.app {n : Nat} {a1 a2 b1 b2 : RW} (h1 : RR n a1 a2) (h2 : RR n b1 b2) :
    RR n (a1 ++ b1) (a2 ++ b2) := by
  unfold RR at *; rw [mkw_append, mkw_append]; exact BraidRel.cong_append h1 h2
theorem RR.appL {n : Nat} (a : RW) {b1 b2 : RW} (h : RR n b1 b2) : RR n (a ++ b1) (a ++ b2) :=
  RR.app (RR.rfl' a) h
theorem RR.appR {n : Nat} {a1 a2 : RW} (b : RW) (h : RR n a1 a2) : RR n (a1 ++ b) (a2 ++ b) :=
  RR.app h (RR.rfl' b)
theorem RR.of_eq {n : Nat} {l1 l2 : RW} (h : l1 = l2) : RR n l1 l2 := by subst h; exact RR.rfl' _

theorem mkw_single (n i : Nat) (s : Bool) (h : i + 1 < n) :
    mkw n [(i, s)] = [(⟨i, by omega⟩, s)] := by
  unfold mkw; rw [List.filterMap_cons, dif_pos (by omega)]; rfl

theorem mkw_pair (n i j : Nat) (s t : Bool) (hi : i + 1 < n) (hj : j + 1 < n) :
    mkw n [(i, s), (j, t)] = [(⟨i, by omega⟩, s), (⟨j, by omega⟩, t)] := by
  show mkw n ([(i, s)] ++ [(j, t)]) = _
  rw [mkw_append, mkw_single n i s hi, mkw_single n j t hj]; rfl

theorem mkw_triple (n i j k : Nat) (s t u : Bool) (hi : i + 1 < n) (hj : j + 1 < n) (hk : k + 1 < n) :
    mkw n [(i, s), (j, t), (k, u)] = [(⟨i, by omega⟩, s), (⟨j, by omega⟩, t), (⟨k, by omega⟩, u)] := by
  show mkw n ([(i, s)] ++ [(j, t)] ++ [(k, u)]) = _
  rw [mkw_append, mkw_append, mkw_single n i s hi, mkw_single n j t hj, mkw_single n k u hk]; rfl

theorem RR.cancel {n : Nat} (i : Nat) (s : Bool) (h : i + 1 < n) : RR n [(i, s), (i, !s)] [] := by
  unfold RR; rw [mkw_pair n i i s (!s) h h]
  cases s
  · exact BraidRel.inv_left _
  · exact BraidRel.inv_right _

theorem RR.cancel' {n : Nat} (i : Nat) (s : Bool) (h : i + 1 < n) : RR n [(i, !s), (i, s)] [] := by
  have := RR.cancel (n := n) i (!s) h
  rw [Bool.not_not] at this
  exact this

theorem RR.farTT {n : Nat} (i j : Nat) (hij : i + 1 < j) (h : j + 1 < n) :
    RR n [(i, true), (j, true)] [(j, true), (i, true)] := by
  unfold RR; rw [mkw_pair n i j _ _ (by omega) h, mkw_pair n j i _ _ h (by omega)]
  exact BraidRel.far_comm ⟨i, by omega⟩ ⟨j, by omega⟩ hij

theorem RR.artin' {n : Nat} (i : Nat) (h : i + 2 < n) :
    RR n [(i, true), (i + 1, true), (i, true)] [(i + 1, true), (i, true), (i + 1, true)] := by
  unfold RR
  rw [mkw_triple n i (i + 1) i _ _ _ (by omega) h (by omega),
    mkw_triple n (i + 1) i (i + 1) _ _ _ h (by omega) h]
  exact BraidRel.artin ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl

/-- if a·b ~ b·a and a has inverse a', then a'·b ~ b·a' -/
theorem RR.comm_inv {n : Nat} {a a' b : RW} (hab : RR n (a ++ b) (b ++ a))
    (h1 : RR n (a' ++ a) []) (h2 : RR n (a ++ a') []) : RR n (a' ++ b) (b ++ a') := by
  -- a' b ~ a' b (a a') ~ a' (b a) a' ~ a' (a b) a' ~ (a' a) b a' ~ b a'
  have s1 : RR n (a' ++ b) (a' ++ b ++ (a ++ a')) := by
    have := RR.appL (a' ++ b) (RR.symm' h2)
    simpa using this
  have s2 : RR n (a' ++ b ++ (a ++ a')) (a' ++ (b ++ a) ++ a') := RR.of_eq (by simp)
  have s3 : RR n (a' ++ (b ++ a) ++ a') (a' ++ (a ++ b) ++ a') :=
    RR.appR a' (RR.appL a' (RR.symm' hab))
  have s4 : RR n (a' ++ (a ++ b) ++ a') ((a' ++ a) ++ (b ++ a')) := RR.of_eq (by simp)
  have s5 : RR n ((a' ++ a) ++ (b ++ a')) ([] ++ (b ++ a')) := RR.appR _ h1
  exact s1.tr (s2.tr (s3.tr (s4.tr (s5.tr (RR.of_eq (by simp))))))

theorem RR.comm_symm {n : Nat} {a b : RW} (h : RR n (a ++ b) (b ++ a)) : RR n (b ++ a) (a ++ b) :=
  RR.symm' h

/-- far commutation for all sign combinations -/
theorem RR.far {n : Nat} (i j : Nat) (s t : Bool) (hij : i + 1 < j ∨ j + 1 < i)
    (hi : i + 1 < n) (hj : j + 1 < n) : RR n [(i, s), (j, t)] [(j, t), (i, s)] := by
  have tt : ∀ i j : Nat, (i + 1 < j ∨ j + 1 < i) → i + 1 < n → j + 1 < n →
      RR n ([(i, true)] ++ [(j, true)]) ([(j, true)] ++ [(i, true)]) := by
    intro i j hij hi hj
    rcases hij with h | h
    · exact RR.farTT i j h hj
    · exact RR.symm' (RR.farTT j i h hi)
  have ft : ∀ i j : Nat, (i + 1 < j ∨ j + 1 < i) → i + 1 < n → j + 1 < n →
      RR n ([(i, false)] ++ [(j, true)]) ([(j, true)] ++ [(i, false)]) := by
    intro i j hij hi hj
    exact RR.comm_inv (tt i j hij hi hj) (RR.cancel' i true hi) (RR.cancel i true hi)
  have tf : ∀ i j : Nat, (i + 1 < j ∨ j + 1 < i) → i + 1 < n → j + 1 < n →
      RR n ([(i, true)] ++ [(j, false)]) ([(j, false)] ++ [(i, true)]) := by
    intro i j hij hi hj
    exact RR.symm' (ft j i (by omega) hj hi)
  have ff : ∀ i j : Nat, (i + 1 < j ∨ j + 1 < i) → i + 1 < n → j + 1 < n →
      RR n ([(i, false)] ++ [(j, false)]) ([(j, false)] ++ [(i, false)]) := by
    intro i j hij hi hj
    exact RR.comm_inv (tf i j hij hi hj) (RR.cancel' i true hi) (RR.cancel i true hi)
  cases s <;> cases t
  · exact ff i j hij hi hj
  · exact ft i j hij hi hj
  · exact tf i j hij hi hj
  · exact tt i j hij hi hj

/-- all indices below `n - 1` -/
def InR (n : Nat) (l : RW) : Prop := ∀ q ∈ l, q.1 + 1 < n

theorem InR.append {n : Nat} {a b : RW} (ha : InR n a) (hb : InR n b) : InR n (a ++ b) := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact ha q h
  · exact hb q h

/-- word commutation from pairwise far indices -/
theorem RR.comm_gen_word {n : Nat} (i : Nat) (s : Bool) (hi : i + 1 < n) :
    ∀ (v : RW), InR n v → (∀ q ∈ v, i + 1 < q.1 ∨ q.1 + 1 < i) →
      RR n ([(i, s)] ++ v) (v ++ [(i, s)]) := by
  intro v
  induction v with
  | nil => intro _ _; exact RR.rfl' _
  | cons q v ih =>
    intro hv hf
    have hq := hf q List.mem_cons_self
    have hqr := hv q List.mem_cons_self
    have ih' := ih (fun r hr => hv r (List.mem_cons_of_mem _ hr)) (fun r hr => hf r (List.mem_cons_of_mem _ hr))
    have s1 : RR n ([(i, s)] ++ q :: v) ([(i, s), q] ++ v) := RR.of_eq (by simp)
    have s2 : RR n ([(i, s), q] ++ v) ([q, (i, s)] ++ v) := by
      apply RR.appR
      obtain ⟨j, t⟩ := q
      exact RR.far i j s t hq hi hqr
    have s3 : RR n ([q, (i, s)] ++ v) ([q] ++ ([(i, s)] ++ v)) := RR.of_eq (by simp)
    have s4 : RR n ([q] ++ ([(i, s)] ++ v)) ([q] ++ (v ++ [(i, s)])) := RR.appL _ ih'
    exact s1.tr (s2.tr (s3.tr (s4.tr (RR.of_eq (by simp)))))

theorem RR.comm_words {n : Nat} :
    ∀ (u v : RW), InR n u → InR n v → (∀ p ∈ u, ∀ q ∈ v, p.1 + 1 < q.1 ∨ q.1 + 1 < p.1) →
      RR n (u ++ v) (v ++ u) := by
  intro u
  induction u with
  | nil => intro v _ _ _; exact RR.of_eq (by simp)
  | cons p u ih =>
    intro v hu hv hf
    have hp := hu p List.mem_cons_self
    have ih' := ih v (fun r hr => hu r (List.mem_cons_of_mem _ hr)) hv
      (fun r hr q hq => hf r (List.mem_cons_of_mem _ hr) q hq)
    have hg := RR.comm_gen_word (n := n) p.1 p.2 hp v hv (fun q hq => hf p List.mem_cons_self q hq)
    have s1 : RR n (p :: u ++ v) ([p] ++ (u ++ v)) := RR.of_eq (by simp)
    have s2 : RR n ([p] ++ (u ++ v)) ([p] ++ (v ++ u)) := RR.appL _ ih'
    have s3 : RR n ([p] ++ (v ++ u)) (([p] ++ v) ++ u) := RR.of_eq (by simp)
    have s4 : RR n (([p] ++ v) ++ u) ((v ++ [p]) ++ u) := RR.appR _ (by simpa using hg)
    exact s1.tr (s2.tr (s3.tr (s4.tr (RR.of_eq (by simp)))))

/-- inverse word -/
def rinv : RW → RW
  | [] => []
  | (i, s) :: rest => rinv rest ++ [(i, !s)]

theorem RR.inv_cancel {n : Nat} : ∀ (l : RW), InR n l → RR n (rinv l ++ l) [] := by
  intro l
  induction l with
  | nil => intro _; exact RR.rfl' _
  | cons p l ih =>
    intro hl
    obtain ⟨i, s⟩ := p
    have hi := hl (i, s) List.mem_cons_self
    have ih' := ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
    have s1 : RR n (rinv ((i, s) :: l) ++ (i, s) :: l) (rinv l ++ ([(i, !s), (i, s)] ++ l)) :=
      RR.of_eq (by simp [rinv])
    have s2 : RR n (rinv l ++ ([(i, !s), (i, s)] ++ l)) (rinv l ++ ([] ++ l)) :=
      RR.appL _ (RR.appR _ (RR.cancel' i s hi))
    exact s1.tr (s2.tr (by simpa using ih'))

theorem RR.cancel_inv {n : Nat} : ∀ (l : RW), InR n l → RR n (l ++ rinv l) [] := by
  intro l
  induction l with
  | nil => intro _; exact RR.rfl' _
  | cons p l ih =>
    intro hl
    obtain ⟨i, s⟩ := p
    have hi := hl (i, s) List.mem_cons_self
    have ih' := ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
    have s1 : RR n ((i, s) :: l ++ rinv ((i, s) :: l)) ([(i, s)] ++ (l ++ rinv l) ++ [(i, !s)]) :=
      RR.of_eq (by simp [rinv])
    have s2 : RR n ([(i, s)] ++ (l ++ rinv l) ++ [(i, !s)]) ([(i, s)] ++ [] ++ [(i, !s)]) :=
      RR.appR _ (RR.appL _ ih')
    exact s1.tr (s2.tr (by simpa using RR.cancel (n := n) i s hi))

theorem InR.rinv {n : Nat} : ∀ (l : RW), InR n l → InR n (rinv l) := by
  intro l
  induction l with
  | nil => intro _; exact fun q hq => absurd hq List.not_mem_nil
  | cons p l ih =>
    intro hl
    obtain ⟨i, s⟩ := p
    have ih' := ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
    intro q hq
    simp only [OMA.S_mo_403448.D216.rinv, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | hq
    · exact ih' q hq
    · subst hq; exact hl (i, s) List.mem_cons_self

/-- sliding: if [a'] β ~ β [a] for generator, the same for its inverse -/
theorem RR.slide_inv {n : Nat} {a a' b b' β : RW}
    (h : RR n (a ++ β) (β ++ b)) (ha1 : RR n (a' ++ a) []) (hb2 : RR n (b ++ b') []) :
    RR n (a' ++ β) (β ++ b') := by
  -- a' β ~ a' β (b b') ~ a' (a β) b' ~ β b'
  have s1 : RR n (a' ++ β) (a' ++ (β ++ b) ++ b') := by
    have := RR.appL (a' ++ β) (RR.symm' hb2)
    exact (RR.of_eq (by simp)).tr (this.tr (RR.of_eq (by simp)))
  have s2 : RR n (a' ++ (β ++ b) ++ b') (a' ++ (a ++ β) ++ b') := RR.appR _ (RR.appL _ (RR.symm' h))
  have s3 : RR n (a' ++ (a ++ β) ++ b') ((a' ++ a) ++ (β ++ b')) := RR.of_eq (by simp)
  have s4 : RR n ((a' ++ a) ++ (β ++ b')) ([] ++ (β ++ b')) := RR.appR _ ha1
  exact s1.tr (s2.tr (s3.tr (s4.tr (RR.of_eq (by simp)))))

end OMA.S_mo_403448.D216

namespace OMA.S_mo_403448.D216
open OMA.S_mo_403448

def rspw (k : Nat) : Nat → RW
  | 0 => []
  | b + 1 => (k + b, true) :: rspw k b

def Pi (o : Nat) : Nat → Nat → RW
  | 0, _ => []
  | c + 1, b => rspw o b ++ Pi (o + 1) c b

def rmap (d : Nat) (l : RW) : RW := l.map (fun q => (d + q.1, q.2))

theorem rmap_append (d : Nat) (a b : RW) : rmap d (a ++ b) = rmap d a ++ rmap d b := by
  unfold rmap; rw [List.map_append]

theorem rspw_mem {k b : Nat} {q : Nat × Bool} (h : q ∈ rspw k b) : k ≤ q.1 ∧ q.1 < k + b := by
  induction b with
  | zero => exact absurd h List.not_mem_nil
  | succ b ih =>
    rcases List.mem_cons.mp h with h | h
    · subst h; dsimp only; omega
    · have := ih h; omega

theorem Pi_mem : ∀ {o c b : Nat} {q : Nat × Bool}, q ∈ Pi o c b → o ≤ q.1 ∧ q.1 + 1 < o + c + b := by
  intro o c
  induction c generalizing o with
  | zero => intro b q h; exact absurd h List.not_mem_nil
  | succ c ih =>
    intro b q h
    rcases List.mem_append.mp h with h | h
    · have := rspw_mem h; omega
    · have := ih h; omega

theorem rmap_mem {d : Nat} {l : RW} {q : Nat × Bool} (h : q ∈ rmap d l) : ∃ p ∈ l, q.1 = d + p.1 := by
  unfold rmap at h
  obtain ⟨p, hp, e⟩ := List.mem_map.mp h
  exact ⟨p, hp, by rw [← e]⟩

theorem InR_rspw {n k b : Nat} (h : k + b < n) : InR n (rspw k b) := by
  intro q hq; have := rspw_mem hq; omega

theorem InR_Pi {n o c b : Nat} (h : o + c + b ≤ n) : InR n (Pi o c b) := by
  intro q hq; have := Pi_mem hq; omega

theorem rspw_split (k y z : Nat) : rspw k (y + z) = rspw (k + y) z ++ rspw k y := by
  induction z with
  | zero => simp [rspw]
  | succ z ih =>
    show (k + (y + z), true) :: rspw k (y + z) = ((k + y) + z, true) :: rspw (k + y) z ++ rspw k y
    rw [ih, Nat.add_assoc]; rfl

theorem rmap_rspw (d k b : Nat) : rmap d (rspw k b) = rspw (d + k) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show (d + (k + b), true) :: rmap d (rspw k b) = (d + k + b, true) :: rspw (d + k) b
    rw [ih, Nat.add_assoc]

theorem rmap_Pi (d : Nat) : ∀ (o c b : Nat), rmap d (Pi o c b) = Pi (d + o) c b := by
  intro o c
  induction c generalizing o with
  | zero => intro b; rfl
  | succ c ih =>
    intro b
    show rmap d (rspw o b ++ Pi (o + 1) c b) = rspw (d + o) b ++ Pi (d + o + 1) c b
    rw [rmap_append, rmap_rspw, ih, Nat.add_assoc]

theorem Pi_add (b : Nat) : ∀ (o c d : Nat), Pi o (c + d) b = Pi o c b ++ Pi (o + c) d b := by
  intro o c
  induction c generalizing o with
  | zero => intro d; simp [Pi]
  | succ c ih =>
    intro d
    rw [Nat.succ_add]
    show rspw o b ++ Pi (o + 1) (c + d) b = (rspw o b ++ Pi (o + 1) c b) ++ Pi (o + (c + 1)) d b
    rw [ih, List.append_assoc]
    congr 3
    omega

/-- Q: a generator slides through one pass, moving up by one -/
theorem slideQ {n : Nat} (k : Nat) : ∀ (b v : Nat), v + 1 < b → k + b < n →
    RR n ([(k + v, true)] ++ rspw k b) (rspw k b ++ [(k + v + 1, true)]) := by
  intro b
  induction b with
  | zero => intro v hv; omega
  | succ b ih =>
    intro v hv hn
    by_cases hvb : v + 1 < b
    · have ih' := ih v hvb (by omega)
      have s1 : RR n ([(k + v, true)] ++ rspw k (b + 1)) ([(k + v, true), (k + b, true)] ++ rspw k b) :=
        RR.of_eq (by simp [rspw])
      have s2 : RR n ([(k + v, true), (k + b, true)] ++ rspw k b) ([(k + b, true), (k + v, true)] ++ rspw k b) :=
        RR.appR _ (RR.far _ _ _ _ (by omega) (by omega) (by omega))
      have s3 : RR n ([(k + b, true), (k + v, true)] ++ rspw k b) ([(k + b, true)] ++ ([(k + v, true)] ++ rspw k b)) :=
        RR.of_eq (by simp)
      have s4 := RR.appL [(k + b, true)] ih'
      exact s1.tr (s2.tr (s3.tr (s4.tr (RR.of_eq (by simp [rspw])))))
    · have hb : b = v + 1 := by omega
      subst hb
      -- word: (k+v)(k+v+1)(k+v) ++ rspw k v
      have s1 : RR n ([(k + v, true)] ++ rspw k (v + 1 + 1))
          ([(k + v, true), (k + v + 1, true), (k + v, true)] ++ rspw k v) := by
        apply RR.of_eq
        show [(k + v, true)] ++ ((k + (v + 1), true) :: (k + v, true) :: rspw k v) = _
        simp [Nat.add_assoc]
      have s2 : RR n ([(k + v, true), (k + v + 1, true), (k + v, true)] ++ rspw k v)
          ([(k + v + 1, true), (k + v, true), (k + v + 1, true)] ++ rspw k v) :=
        RR.appR _ (RR.artin' (k + v) (by omega))
      have s3 : RR n ([(k + v + 1, true), (k + v, true), (k + v + 1, true)] ++ rspw k v)
          ([(k + v + 1, true), (k + v, true)] ++ ([(k + v + 1, true)] ++ rspw k v)) := RR.of_eq (by simp)
      have hc := RR.comm_gen_word (n := n) (k + v + 1) true (by omega) (rspw k v) (InR_rspw (by omega))
        (fun q hq => by have := rspw_mem hq; omega)
      have s4 := RR.appL [(k + v + 1, true), (k + v, true)] hc
      refine s1.tr (s2.tr (s3.tr (s4.tr (RR.of_eq ?_))))
      show [(k + v + 1, true), (k + v, true)] ++ (rspw k v ++ [(k + v + 1, true)]) =
        ((k + (v + 1), true) :: (k + v, true) :: rspw k v) ++ [(k + v + 1, true)]
      simp [Nat.add_assoc]

/-- double pass: σ_{v+y} P_v P_{v+1} ~ P_v P_{v+1} σ_v -/
theorem slideDouble {n : Nat} (v : Nat) : ∀ (y : Nat), v + y + 1 < n →
    RR n ([(v + y, true)] ++ rspw v y ++ rspw (v + 1) y) (rspw v y ++ rspw (v + 1) y ++ [(v, true)]) := by
  intro y
  induction y with
  | zero => intro _; exact RR.of_eq (by simp [rspw])
  | succ y ih =>
    intro hn
    have ih' := ih (by omega)
    have hP := InR_rspw (n := n) (k := v) (b := y) (by omega)
    have hc := RR.comm_gen_word (n := n) (v + y + 1) true (by omega) (rspw v y) hP
      (fun q hq => by have := rspw_mem hq; omega)
    -- LHS
    have s1 : RR n ([(v + (y + 1), true)] ++ rspw v (y + 1) ++ rspw (v + 1) (y + 1))
        ([(v + y + 1, true), (v + y, true)] ++ (rspw v y ++ [(v + y + 1, true)]) ++ rspw (v + 1) y) := by
      apply RR.of_eq
      show [(v + (y + 1), true)] ++ ((v + y, true) :: rspw v y) ++ ((v + 1 + y, true) :: rspw (v + 1) y) = _
      simp [Nat.add_assoc, Nat.add_comm 1 y]
    have s2 : RR n ([(v + y + 1, true), (v + y, true)] ++ (rspw v y ++ [(v + y + 1, true)]) ++ rspw (v + 1) y)
        ([(v + y + 1, true), (v + y, true)] ++ ([(v + y + 1, true)] ++ rspw v y) ++ rspw (v + 1) y) :=
      RR.appR _ (RR.appL _ (RR.symm' hc))
    have s3 : RR n ([(v + y + 1, true), (v + y, true)] ++ ([(v + y + 1, true)] ++ rspw v y) ++ rspw (v + 1) y)
        ([(v + y + 1, true), (v + y, true), (v + y + 1, true)] ++ (rspw v y ++ rspw (v + 1) y)) :=
      RR.of_eq (by simp)
    have s4 : RR n ([(v + y + 1, true), (v + y, true), (v + y + 1, true)] ++ (rspw v y ++ rspw (v + 1) y))
        ([(v + y, true), (v + y + 1, true), (v + y, true)] ++ (rspw v y ++ rspw (v + 1) y)) :=
      RR.appR _ (RR.symm' (RR.artin' (v + y) (by omega)))
    have s5 : RR n ([(v + y, true), (v + y + 1, true), (v + y, true)] ++ (rspw v y ++ rspw (v + 1) y))
        ([(v + y, true), (v + y + 1, true)] ++ ([(v + y, true)] ++ rspw v y ++ rspw (v + 1) y)) :=
      RR.of_eq (by simp)
    have s6 := RR.appL [(v + y, true), (v + y + 1, true)] ih'
    -- RHS
    have t1 : RR n ([(v + y, true), (v + y + 1, true)] ++ (rspw v y ++ rspw (v + 1) y ++ [(v, true)]))
        ([(v + y, true)] ++ ([(v + y + 1, true)] ++ rspw v y) ++ rspw (v + 1) y ++ [(v, true)]) :=
      RR.of_eq (by simp)
    have t2 : RR n ([(v + y, true)] ++ ([(v + y + 1, true)] ++ rspw v y) ++ rspw (v + 1) y ++ [(v, true)])
        ([(v + y, true)] ++ (rspw v y ++ [(v + y + 1, true)]) ++ rspw (v + 1) y ++ [(v, true)]) :=
      RR.appR _ (RR.appR _ (RR.appL _ hc))
    have t3 : RR n ([(v + y, true)] ++ (rspw v y ++ [(v + y + 1, true)]) ++ rspw (v + 1) y ++ [(v, true)])
        (rspw v (y + 1) ++ rspw (v + 1) (y + 1) ++ [(v, true)]) := by
      apply RR.of_eq
      show _ = ((v + y, true) :: rspw v y) ++ ((v + 1 + y, true) :: rspw (v + 1) y) ++ [(v, true)]
      simp [Nat.add_assoc, Nat.add_comm 1 y]
    exact s1.tr (s2.tr (s3.tr (s4.tr (s5.tr (s6.tr (t1.tr (t2.tr t3)))))))

/-- first-block generator slides through the block braid -/
theorem slideA {n b : Nat} : ∀ (c o v : Nat), o ≤ v → v + 1 < o + c → o + c + b ≤ n →
    RR n ([(b + v, true)] ++ Pi o c b) (Pi o c b ++ [(v, true)]) := by
  intro c
  induction c with
  | zero => intro o v h1 h2; omega
  | succ c ih =>
    intro o v h1 h2 hn
    by_cases hv : v = o
    · subst hv
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      have hd := slideDouble (n := n) v b (by omega)
      have hP := InR_Pi (n := n) (o := v + 1 + 1) (c := c') (b := b) (by omega)
      have hc := RR.comm_gen_word (n := n) v true (by omega) (Pi (v + 1 + 1) c' b) hP
        (fun q hq => by have := Pi_mem hq; omega)
      have s1 : RR n ([(b + v, true)] ++ Pi v (c' + 1 + 1) b)
          ([(v + b, true)] ++ rspw v b ++ rspw (v + 1) b ++ Pi (v + 1 + 1) c' b) := by
        apply RR.of_eq
        show [(b + v, true)] ++ (rspw v b ++ (rspw (v + 1) b ++ Pi (v + 1 + 1) c' b)) = _
        simp [Nat.add_comm b v]
      have s2 := RR.appR (Pi (v + 1 + 1) c' b) hd
      have s3 : RR n (rspw v b ++ rspw (v + 1) b ++ [(v, true)] ++ Pi (v + 1 + 1) c' b)
          (rspw v b ++ rspw (v + 1) b ++ ([(v, true)] ++ Pi (v + 1 + 1) c' b)) := RR.of_eq (by simp)
      have s4 := RR.appL (rspw v b ++ rspw (v + 1) b) hc
      refine s1.tr (s2.tr (s3.tr (s4.tr (RR.of_eq ?_))))
      show _ = (rspw v b ++ (rspw (v + 1) b ++ Pi (v + 1 + 1) c' b)) ++ [(v, true)]
      simp
    · have ih' := ih (o + 1) v (by omega) (by omega) (by omega)
      have hc := RR.comm_gen_word (n := n) (b + v) true (by omega) (rspw o b) (InR_rspw (by omega))
        (fun q hq => by have := rspw_mem hq; omega)
      have s1 : RR n ([(b + v, true)] ++ Pi o (c + 1) b) (([(b + v, true)] ++ rspw o b) ++ Pi (o + 1) c b) :=
        RR.of_eq (by simp [Pi])
      have s2 := RR.appR (Pi (o + 1) c b) hc
      have s3 : RR n (rspw o b ++ [(b + v, true)] ++ Pi (o + 1) c b)
          (rspw o b ++ ([(b + v, true)] ++ Pi (o + 1) c b)) := RR.of_eq (by simp)
      have s4 := RR.appL (rspw o b) ih'
      exact s1.tr (s2.tr (s3.tr (s4.tr (RR.of_eq (by simp [Pi])))))

/-- second-block generator slides through the block braid -/
theorem slideB {n b : Nat} (v : Nat) (hv : v + 1 < b) : ∀ (c o : Nat), o + c + b ≤ n →
    RR n ([(o + v, true)] ++ Pi o c b) (Pi o c b ++ [(o + c + v, true)]) := by
  intro c
  induction c with
  | zero => intro o _; exact RR.of_eq (by simp [Pi])
  | succ c ih =>
    intro o hn
    have hq := slideQ (n := n) o b v hv (by omega)
    have ih' := ih (o + 1) (by omega)
    have s1 : RR n ([(o + v, true)] ++ Pi o (c + 1) b) (([(o + v, true)] ++ rspw o b) ++ Pi (o + 1) c b) :=
      RR.of_eq (by simp [Pi])
    have s2 := RR.appR (Pi (o + 1) c b) hq
    have s3 : RR n (rspw o b ++ [(o + v + 1, true)] ++ Pi (o + 1) c b)
        (rspw o b ++ ([(o + 1 + v, true)] ++ Pi (o + 1) c b)) := RR.of_eq (by simp [Nat.add_right_comm])
    have s4 := RR.appL (rspw o b) ih'
    refine s1.tr (s2.tr (s3.tr (s4.tr (RR.of_eq ?_))))
    show rspw o b ++ (Pi (o + 1) c b ++ [(o + 1 + c + v, true)]) =
      (rspw o b ++ Pi (o + 1) c b) ++ [(o + (c + 1) + v, true)]
    simp [Nat.add_right_comm, Nat.add_assoc]

end OMA.S_mo_403448.D216

namespace OMA.S_mo_403448.D216
open OMA.S_mo_403448

theorem vals_mkw (n : Nat) : ∀ (l : RW), InR n l → vals (mkw n l) = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons q l ih =>
    intro hl
    have hq := hl q List.mem_cons_self
    have ih' := ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
    show vals (List.filterMap _ (q :: l)) = q :: l
    rw [List.filterMap_cons, dif_pos (by omega)]
    show (q.1, q.2) :: vals (mkw n l) = q :: l
    rw [ih']

theorem InR_vals {n : Nat} (w : BraidWord n) : InR n (vals w) := by
  intro q hq
  unfold vals at hq
  obtain ⟨p, _, e⟩ := List.mem_map.mp hq
  rw [← e]
  have := p.1.isLt
  dsimp only
  omega

theorem vals_lt {n : Nat} (w : BraidWord n) : ∀ q ∈ vals w, q.1 + 1 < n := InR_vals w

theorem vals_spw {n : Nat} (k : Nat) : ∀ (b : Nat) (h : k + b < n), vals (singlePassWord k b h) = rspw k b := by
  intro b
  induction b with
  | zero => intro _; rfl
  | succ b ih =>
    intro h
    show (k + b, true) :: vals (singlePassWord k b (by omega)) = (k + b, true) :: rspw k b
    rw [ih]

theorem vals_map_succ {n m : Nat} (w : BraidWord m) (f : Fin (m - 1) → Fin (n - 1))
    (hf : ∀ i, (f i).val = i.val + 1) :
    vals (w.map (fun p => (f p.1, p.2))) = rmap 1 (vals w) := by
  unfold vals rmap
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro p _
  show ((f p.1).val, p.2) = (1 + p.1.val, p.2)
  rw [hf, Nat.add_comm]

theorem vals_bbw : ∀ (a b : Nat), vals (blockBraidWord a b) = Pi 0 a b := by
  intro a
  induction a with
  | zero => intro b; rfl
  | succ a ih =>
    intro b
    show vals (singlePassWord 0 b _ ++ (blockBraidWord a b).map _) = rspw 0 b ++ Pi 1 a b
    rw [vals_append, vals_spw]
    congr 1
    rw [show Pi 1 a b = rmap 1 (vals (blockBraidWord a b)) by rw [ih, rmap_Pi]]
    unfold vals rmap
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro p _
    show (p.1.val + 1, p.2) = (1 + p.1.val, p.2)
    rw [Nat.add_comm]

theorem vals_tensor {a b : Nat} (w1 : BraidWord a) (w2 : BraidWord b) :
    vals (braidWordTensor w1 w2) = vals w1 ++ rmap a (vals w2) := by
  unfold braidWordTensor
  rw [vals_append]
  unfold vals rmap
  rw [List.map_map, List.map_map, List.map_map]
  rfl

theorem vals_inv {n : Nat} : ∀ (w : BraidWord n), vals (braidWordInv w) = rinv (vals w) := by
  intro w
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i, s⟩ := p
    show vals (braidWordInv w ++ [(i, !s)]) = rinv (vals w) ++ [(i.val, !s)]
    rw [vals_append, ih]; rfl

theorem q_of_RR {n : Nat} (w1 w2 : BraidWord n) (h : RR n (vals w1) (vals w2)) :
    Quot.mk (BraidRel n) w1 = Quot.mk (BraidRel n) w2 := by
  apply Quot.sound
  unfold RR at h
  rw [mkw_vals, mkw_vals] at h
  exact h

theorem rx_braid {a b : Nat} (h : a = b) (w1 : BraidWord a) (w2 : BraidWord b) (hv : vals w1 = vals w2) :
    reidx BraidCat.Aut h (Quot.mk (BraidRel a) w1) = Quot.mk (BraidRel b) w2 := by
  subst h
  rw [vals_inj hv]
  rfl

theorem rmap_zero (l : RW) : rmap 0 l = l := by
  unfold rmap
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro p _
  show (0 + p.1, p.2) = p
  rw [Nat.zero_add]

theorem rmap_rmap (d e : Nat) (l : RW) : rmap d (rmap e l) = rmap (d + e) l := by
  unfold rmap
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  show (d + (e + p.1), p.2) = (d + e + p.1, p.2)
  rw [Nat.add_assoc]

theorem rmap_mem_ge {d : Nat} {l : RW} {q : Nat × Bool} (h : q ∈ rmap d l) : d ≤ q.1 := by
  obtain ⟨p, _, e⟩ := rmap_mem h; omega

theorem InR_rmap {n d m : Nat} {l : RW} (hl : InR m l) (h : d + m ≤ n) : InR n (rmap d l) := by
  intro q hq
  obtain ⟨p, hp, e⟩ := rmap_mem hq
  have := hl p hp
  omega

/-- word-level slides -/
theorem slideWordA (x y : Nat) : ∀ (F : RW), (∀ q ∈ F, q.1 + 1 < x) →
    RR (x + y) (rmap y F ++ Pi 0 x y) (Pi 0 x y ++ F) := by
  intro F
  induction F with
  | nil => intro _; exact RR.of_eq (by simp [rmap])
  | cons p F ih =>
    intro hF
    obtain ⟨i, s⟩ := p
    have hi := hF (i, s) List.mem_cons_self
    have ih' := ih (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    have hgT : RR (x + y) ([(y + i, true)] ++ Pi 0 x y) (Pi 0 x y ++ [(i, true)]) :=
      slideA (n := x + y) (b := y) x 0 i (Nat.zero_le _) (by omega) (by omega)
    have hg : RR (x + y) ([(y + i, s)] ++ Pi 0 x y) (Pi 0 x y ++ [(i, s)]) := by
      cases s
      · exact RR.slide_inv hgT (RR.cancel' (y + i) true (by omega)) (RR.cancel i true (by omega))
      · exact hgT
    have s1 : RR (x + y) (rmap y ((i, s) :: F) ++ Pi 0 x y) ([(y + i, s)] ++ (rmap y F ++ Pi 0 x y)) :=
      RR.of_eq (by simp [rmap])
    have s2 := RR.appL [(y + i, s)] ih'
    have s3 : RR (x + y) ([(y + i, s)] ++ (Pi 0 x y ++ F)) (([(y + i, s)] ++ Pi 0 x y) ++ F) :=
      RR.of_eq (by simp)
    have s4 := RR.appR F hg
    exact s1.tr (s2.tr (s3.tr (s4.tr (RR.of_eq (by simp)))))

theorem slideWordB (x y : Nat) : ∀ (G : RW), (∀ q ∈ G, q.1 + 1 < y) →
    RR (x + y) (G ++ Pi 0 x y) (Pi 0 x y ++ rmap x G) := by
  intro G
  induction G with
  | nil => intro _; exact RR.of_eq (by simp [rmap])
  | cons p G ih =>
    intro hG
    obtain ⟨i, s⟩ := p
    have hi := hG (i, s) List.mem_cons_self
    have ih' := ih (fun r hr => hG r (List.mem_cons_of_mem _ hr))
    have hgT : RR (x + y) ([(i, true)] ++ Pi 0 x y) (Pi 0 x y ++ [(x + i, true)]) := by
      have := slideB (n := x + y) (b := y) i hi x 0 (by omega)
      simpa using this
    have hg : RR (x + y) ([(i, s)] ++ Pi 0 x y) (Pi 0 x y ++ [(x + i, s)]) := by
      cases s
      · exact RR.slide_inv hgT (RR.cancel' i true (by omega)) (RR.cancel (x + i) true (by omega))
      · exact hgT
    have s1 : RR (x + y) ((i, s) :: G ++ Pi 0 x y) ([(i, s)] ++ (G ++ Pi 0 x y)) := RR.of_eq (by simp)
    have s2 := RR.appL [(i, s)] ih'
    have s3 : RR (x + y) ([(i, s)] ++ (Pi 0 x y ++ rmap x G)) (([(i, s)] ++ Pi 0 x y) ++ rmap x G) :=
      RR.of_eq (by simp)
    have s4 := RR.appR (rmap x G) hg
    exact s1.tr (s2.tr (s3.tr (s4.tr (RR.of_eq (by simp [rmap])))))

theorem hex1_raw (y z N : Nat) : ∀ (c o : Nat), o + c + y + z ≤ N →
    RR N (Pi o c (y + z)) (rmap y (Pi o c z) ++ Pi o c y) := by
  intro c
  induction c with
  | zero => intro o _; exact RR.of_eq (by simp [Pi, rmap])
  | succ c ih =>
    intro o hN
    have ih' := ih (o + 1) (by omega)
    have hc := RR.comm_words (n := N) (rspw o y) (rmap y (Pi (o + 1) c z))
      (InR_rspw (by omega)) (InR_rmap (m := o + 1 + c + z) (InR_Pi (Nat.le_refl _)) (by omega))
      (fun p hp q hq => by
        have := rspw_mem hp
        obtain ⟨r, hr, e⟩ := rmap_mem hq
        have := Pi_mem hr
        omega)
    have s1 : RR N (Pi o (c + 1) (y + z)) (rspw (o + y) z ++ rspw o y ++ Pi (o + 1) c (y + z)) := by
      apply RR.of_eq
      show rspw o (y + z) ++ Pi (o + 1) c (y + z) = _
      rw [rspw_split]
    have s2 := RR.appL (rspw (o + y) z ++ rspw o y) ih'
    have s3 : RR N (rspw (o + y) z ++ rspw o y ++ (rmap y (Pi (o + 1) c z) ++ Pi (o + 1) c y))
        (rspw (o + y) z ++ (rspw o y ++ rmap y (Pi (o + 1) c z)) ++ Pi (o + 1) c y) := RR.of_eq (by simp)
    have s4 := RR.appR (Pi (o + 1) c y) (RR.appL (rspw (o + y) z) hc)
    refine s1.tr (s2.tr (s3.tr (s4.tr (RR.of_eq ?_))))
    show _ = rmap y (rspw o z ++ Pi (o + 1) c z) ++ (rspw o y ++ Pi (o + 1) c y)
    rw [rmap_append, rmap_rspw, Nat.add_comm y o]
    simp

end OMA.S_mo_403448.D216

namespace OMA.S_mo_403448.D216
open OMA.S_mo_403448

theorem bindAllN {x : Nat} {P : Braid x → Prop}
    (h : ∀ w : BraidWord x, P (Quot.mk (BraidRel x) w)) : ∀ f, P f := fun f => Quot.ind h f

theorem rx_braidN {a b : Nat} (h : a = b) (w1 : BraidWord a) (w2 : BraidWord b) (hv : vals w1 = vals w2) :
    reidx Braid h (Quot.mk (BraidRel a) w1) = Quot.mk (BraidRel b) w2 := by
  subst h
  rw [vals_inj hv]
  rfl

theorem tensor_mk {a b : Nat} (w1 : BraidWord a) (w2 : BraidWord b) :
    braidTensor (Quot.mk (BraidRel a) w1) (Quot.mk (BraidRel b) w2) =
      Quot.mk (BraidRel (a + b)) (braidWordTensor w1 w2) := rfl

theorem comp_mk {a : Nat} (w1 w2 : BraidWord a) :
    braidComp (Quot.mk (BraidRel a) w1) (Quot.mk (BraidRel a) w2) =
      Quot.mk (BraidRel a) (w1 ++ w2) := rfl

theorem inv_mk {a : Nat} (w : BraidWord a) :
    braidInv (Quot.mk (BraidRel a) w) = Quot.mk (BraidRel a) (braidWordInv w) := rfl

theorem bv1 : ∀ (x : Nat) (f : Braid x), braidComp (Quot.mk (BraidRel x) []) f = f := by
  intro x; refine bindAllN (fun w => ?_); rfl

theorem bv2 : ∀ (x : Nat) (f : Braid x), braidComp f (Quot.mk (BraidRel x) []) = f := by
  intro x; refine bindAllN (fun w => ?_)
  rw [comp_mk, List.append_nil]

theorem bv3 : ∀ (x : Nat) (f g h : Braid x), braidComp (braidComp f g) h = braidComp f (braidComp g h) := by
  intro x
  refine bindAllN (fun u => ?_); refine bindAllN (fun v => ?_); refine bindAllN (fun w => ?_)
  rw [comp_mk, comp_mk, comp_mk, comp_mk, List.append_assoc]

theorem bv4 : ∀ (x : Nat) (f : Braid x), braidComp (braidInv f) f = Quot.mk (BraidRel x) [] := by
  intro x; refine bindAllN (fun w => ?_)
  rw [inv_mk, comp_mk]
  apply q_of_RR
  rw [vals_append, vals_inv]
  exact RR.inv_cancel (vals w) (InR_vals w)

theorem bv5 : ∀ (x : Nat) (f : Braid x), braidComp f (braidInv f) = Quot.mk (BraidRel x) [] := by
  intro x; refine bindAllN (fun w => ?_)
  rw [inv_mk, comp_mk]
  apply q_of_RR
  rw [vals_append, vals_inv]
  exact RR.cancel_inv (vals w) (InR_vals w)

theorem bv6 : ∀ (x y : Nat), braidTensor (Quot.mk (BraidRel x) []) (Quot.mk (BraidRel y) []) =
    Quot.mk (BraidRel (x + y)) [] := fun _ _ => rfl

theorem bv7 : ∀ (x y : Nat) (f₁ g₁ : Braid x) (f₂ g₂ : Braid y),
    braidTensor (braidComp f₁ g₁) (braidComp f₂ g₂) = braidComp (braidTensor f₁ f₂) (braidTensor g₁ g₂) := by
  intro x y
  refine bindAllN (fun F1 => ?_); refine bindAllN (fun G1 => ?_)
  refine bindAllN (fun F2 => ?_); refine bindAllN (fun G2 => ?_)
  rw [comp_mk, comp_mk, tensor_mk, tensor_mk, tensor_mk, comp_mk]
  apply q_of_RR
  simp only [vals_tensor, vals_append, rmap_append]
  have hc := RR.comm_words (n := x + y) (vals G1) (rmap x (vals F2))
    (fun q hq => by have := vals_lt G1 q hq; omega)
    (InR_rmap (InR_vals F2) (Nat.le_refl _))
    (fun p hp q hq => by
      have := vals_lt G1 p hp
      have := rmap_mem_ge hq
      omega)
  have s1 : RR (x + y) (vals F1 ++ vals G1 ++ (rmap x (vals F2) ++ rmap x (vals G2)))
      (vals F1 ++ (vals G1 ++ rmap x (vals F2)) ++ rmap x (vals G2)) := RR.of_eq (by simp)
  have s2 := RR.appR (rmap x (vals G2)) (RR.appL (vals F1) hc)
  exact s1.tr (s2.tr (RR.of_eq (by simp)))

theorem bv8 : ∀ (x y z : Nat) (f : Braid x) (g : Braid y) (h : Braid z),
    reidx Braid (Nat.add_assoc x y z) (braidTensor (braidTensor f g) h) = braidTensor f (braidTensor g h) := by
  intro x y z
  refine bindAllN (fun F => ?_); refine bindAllN (fun G => ?_); refine bindAllN (fun H => ?_)
  rw [tensor_mk, tensor_mk, tensor_mk, tensor_mk]
  apply rx_braidN
  rw [vals_tensor, vals_tensor, vals_tensor, vals_tensor, rmap_append, rmap_rmap, List.append_assoc]

theorem bv9 : ∀ (x : Nat) (f : Braid x),
    reidx Braid (Nat.zero_add x) (braidTensor (Quot.mk (BraidRel 0) []) f) = f := by
  intro x; refine bindAllN (fun F => ?_)
  rw [tensor_mk]
  apply rx_braidN
  rw [vals_tensor, rmap_zero]; rfl

theorem bv10 : ∀ (x : Nat) (f : Braid x),
    reidx Braid (Nat.add_zero x) (braidTensor f (Quot.mk (BraidRel 0) [])) = f := by
  intro x; refine bindAllN (fun F => ?_)
  rw [tensor_mk]
  apply rx_braidN
  rw [vals_tensor]; simp [vals, rmap]

theorem bb1 : ∀ (x y : Nat) (f : Braid x) (g : Braid y),
    braidComp (reidx Braid (Nat.add_comm y x) (braidTensor g f))
      (Quot.mk (BraidRel (x + y)) (blockBraidWord x y)) =
    braidComp (Quot.mk (BraidRel (x + y)) (blockBraidWord x y)) (braidTensor f g) := by
  intro x y
  refine bindAllN (fun F => ?_); refine bindAllN (fun G => ?_)
  rw [tensor_mk, tensor_mk]
  have hIn : InR (x + y) (vals G ++ rmap y (vals F)) :=
    InR.append (fun q hq => by have := vals_lt G q hq; omega)
      (InR_rmap (InR_vals F) (by omega))
  rw [rx_braidN (Nat.add_comm y x) (braidWordTensor G F) (mkw (x + y) (vals G ++ rmap y (vals F)))
    (by rw [vals_mkw _ _ hIn, vals_tensor])]
  rw [comp_mk, comp_mk]
  apply q_of_RR
  rw [vals_append, vals_append, vals_mkw _ _ hIn, vals_bbw, vals_tensor]
  have a1 := slideWordA x y (vals F) (fun q hq => vals_lt F q hq)
  have b1 := slideWordB x y (vals G) (fun q hq => vals_lt G q hq)
  have c1 := RR.comm_words (n := x + y) (rmap x (vals G)) (vals F)
    (InR_rmap (InR_vals G) (by omega)) (fun q hq => by have := vals_lt F q hq; omega)
    (fun p hp q hq => by
      have := vals_lt F q hq
      have := rmap_mem_ge hp
      omega)
  have s1 : RR (x + y) (vals G ++ rmap y (vals F) ++ Pi 0 x y) (vals G ++ (rmap y (vals F) ++ Pi 0 x y)) :=
    RR.of_eq (by simp)
  have s2 := RR.appL (vals G) a1
  have s3 : RR (x + y) (vals G ++ (Pi 0 x y ++ vals F)) ((vals G ++ Pi 0 x y) ++ vals F) := RR.of_eq (by simp)
  have s4 := RR.appR (vals F) b1
  have s5 : RR (x + y) (Pi 0 x y ++ rmap x (vals G) ++ vals F) (Pi 0 x y ++ (rmap x (vals G) ++ vals F)) :=
    RR.of_eq (by simp)
  have s6 := RR.appL (Pi 0 x y) c1
  exact s1.tr (s2.tr (s3.tr (s4.tr (s5.tr s6))))

theorem bb2 : ∀ (x y z : Nat) (h1 : y + (x + z) = x + (y + z)),
    Quot.mk (BraidRel (x + (y + z))) (blockBraidWord x (y + z)) =
    braidComp (reidx Braid h1 (braidTensor (Quot.mk (BraidRel y) []) (Quot.mk (BraidRel (x + z)) (blockBraidWord x z))))
      (reidx Braid (Nat.add_assoc x y z)
        (braidTensor (Quot.mk (BraidRel (x + y)) (blockBraidWord x y)) (Quot.mk (BraidRel z) []))) := by
  intro x y z h1
  rw [tensor_mk, tensor_mk]
  have hIn1 : InR (x + (y + z)) (rmap y (Pi 0 x z)) := InR_rmap (InR_Pi (Nat.le_refl _)) (by omega)
  have hIn2 : InR (x + (y + z)) (Pi 0 x y) := InR_Pi (by omega)
  rw [rx_braidN _ (braidWordTensor [] (blockBraidWord x z)) (mkw (x + (y + z)) (rmap y (Pi 0 x z)))
      (by rw [vals_mkw _ _ hIn1, vals_tensor, vals_bbw]; rfl),
    rx_braidN _ (braidWordTensor (blockBraidWord x y) []) (mkw (x + (y + z)) (Pi 0 x y))
      (by rw [vals_mkw _ _ hIn2, vals_tensor, vals_bbw]; simp [vals, rmap])]
  rw [comp_mk]
  apply q_of_RR
  rw [vals_append, vals_mkw _ _ hIn1, vals_mkw _ _ hIn2, vals_bbw]
  exact hex1_raw y z (x + (y + z)) x 0 (by omega)

theorem bb3 : ∀ (x y z : Nat) (h1 : x + z + y = x + y + z),
    Quot.mk (BraidRel (x + y + z)) (blockBraidWord (x + y) z) =
    braidComp (reidx Braid h1 (braidTensor (Quot.mk (BraidRel (x + z)) (blockBraidWord x z)) (Quot.mk (BraidRel y) [])))
      (reidx Braid (Nat.add_assoc x y z).symm
        (braidTensor (Quot.mk (BraidRel x) []) (Quot.mk (BraidRel (y + z)) (blockBraidWord y z)))) := by
  intro x y z h1
  rw [tensor_mk, tensor_mk]
  have hIn1 : InR (x + y + z) (Pi 0 x z) := InR_Pi (by omega)
  have hIn2 : InR (x + y + z) (rmap x (Pi 0 y z)) := InR_rmap (InR_Pi (Nat.le_refl _)) (by omega)
  rw [rx_braidN _ (braidWordTensor (blockBraidWord x z) []) (mkw (x + y + z) (Pi 0 x z))
      (by rw [vals_mkw _ _ hIn1, vals_tensor, vals_bbw]; simp [vals, rmap]),
    rx_braidN _ (braidWordTensor [] (blockBraidWord y z)) (mkw (x + y + z) (rmap x (Pi 0 y z)))
      (by rw [vals_mkw _ _ hIn2, vals_tensor, vals_bbw]; rfl)]
  rw [comp_mk]
  apply q_of_RR
  rw [vals_append, vals_mkw _ _ hIn1, vals_mkw _ _ hIn2, vals_bbw, rmap_Pi, Pi_add]
  exact RR.of_eq (by simp)

theorem catBraidValid : IsValidMonoidalGroupoid BraidCat :=
  ⟨bv1, bv2, bv3, bv4, bv5, bv6, bv7, bv8, bv9, bv10⟩

theorem catBraidBraided : IsBraided BraidCat :=
  ⟨bb1, fun x y z => bb2 x y z _, fun x y z => bb3 x y z _⟩

end OMA.S_mo_403448.D216

namespace OMA.S_mo_403448.D216
open OMA.S_mo_403448

def pval {n : Nat} (σ : Perm n) (k : Nat) : Nat := if h : k < n then (σ.toFun ⟨k, h⟩).val else k

theorem perm_ext {n : Nat} {σ τ : Perm n} (h : ∀ i, (σ.toFun i).val = (τ.toFun i).val) : σ = τ := by
  have hfun : σ.toFun = τ.toFun := funext (fun i => Fin.ext (h i))
  have hinv : σ.invFun = τ.invFun := funext (fun i => by
    have := congrArg σ.invFun (τ.right_inv i)
    rw [← hfun, σ.left_inv] at this
    exact this.symm)
  cases σ; cases τ; cases hfun; cases hinv; rfl

theorem pval_ext {n : Nat} {σ τ : Perm n} (h : ∀ k, pval σ k = pval τ k) : σ = τ := by
  apply perm_ext
  intro i
  have := h i.val
  unfold pval at this
  rw [dif_pos i.isLt, dif_pos i.isLt] at this
  exact this

theorem pval_lt {n : Nat} (σ : Perm n) (k : Nat) (h : k < n) : pval σ k < n := by
  unfold pval; rw [dif_pos h]; exact Fin.isLt _

theorem pval_ge {n : Nat} (σ : Perm n) (k : Nat) (h : ¬ k < n) : pval σ k = k := by
  unfold pval; rw [dif_neg h]

theorem pval_fin {n : Nat} (σ : Perm n) (i : Fin n) : pval σ i.val = (σ.toFun i).val := by
  unfold pval; rw [dif_pos i.isLt]

theorem pval_comp {n : Nat} (σ τ : Perm n) (k : Nat) : pval (Perm.comp σ τ) k = pval σ (pval τ k) := by
  by_cases h : k < n
  · have e1 : pval τ k = (τ.toFun ⟨k, h⟩).val := by unfold pval; rw [dif_pos h]
    rw [e1]
    unfold pval
    rw [dif_pos h, dif_pos (Fin.isLt _)]
    rfl
  · rw [pval_ge _ _ h, pval_ge _ _ h, pval_ge _ _ h]

theorem pval_id (n k : Nat) : pval (Perm.id n) k = k := by
  unfold pval; split <;> rfl

theorem pval_reidx {a b : Nat} (h : a = b) (σ : Perm a) (k : Nat) : pval (reidx Perm h σ) k = pval σ k := by
  subst h; rfl

theorem pval_tensor {a b : Nat} (σ : Perm a) (τ : Perm b) (k : Nat) :
    pval (Perm.tensor σ τ) k = if k < a then pval σ k else if k < a + b then a + pval τ (k - a) else k := by
  by_cases h1 : k < a
  · rw [if_pos h1]
    unfold pval
    rw [dif_pos (by omega), dif_pos h1]
    show (if h : k < a then _ else _ : Fin (a + b)).val = _
    rw [dif_pos h1]
  · rw [if_neg h1]
    by_cases h2 : k < a + b
    · rw [if_pos h2]
      unfold pval
      rw [dif_pos h2, dif_pos (by omega)]
      show (if h : k < a then _ else _ : Fin (a + b)).val = _
      rw [dif_neg h1]
    · rw [if_neg h2, pval_ge _ _ h2]

theorem pval_swap (a b k : Nat) :
    pval (Perm.blockSwap a b) k = if k < a then k + b else if k < a + b then k - a else k := by
  by_cases h1 : k < a
  · rw [if_pos h1]
    unfold pval
    rw [dif_pos (by omega)]
    show (if h : k < a then _ else _ : Fin (a + b)).val = _
    rw [dif_pos h1]
  · rw [if_neg h1]
    by_cases h2 : k < a + b
    · rw [if_pos h2]
      unfold pval
      rw [dif_pos h2]
      show (if h : k < a then _ else _ : Fin (a + b)).val = _
      rw [dif_neg h1]
    · rw [if_neg h2, pval_ge _ _ h2]

theorem fv7 : ∀ (x y : Nat) (f₁ g₁ : Perm x) (f₂ g₂ : Perm y),
    Perm.tensor (Perm.comp f₁ g₁) (Perm.comp f₂ g₂) = Perm.comp (Perm.tensor f₁ f₂) (Perm.tensor g₁ g₂) := by
  intro x y f₁ g₁ f₂ g₂
  apply pval_ext
  intro k
  rw [pval_comp, pval_tensor, pval_tensor, pval_tensor, pval_comp, pval_comp]
  by_cases h1 : k < x
  · have := pval_lt g₁ k h1
    simp [h1, this]
  · by_cases h2 : k < x + y
    · have := pval_lt g₂ (k - x) (by omega)
      simp [h1, h2, this]
      omega
    · simp [h1, h2]

theorem fv6 : ∀ (x y : Nat), Perm.tensor (Perm.id x) (Perm.id y) = Perm.id (x + y) := by
  intro x y
  apply pval_ext
  intro k
  rw [pval_tensor, pval_id, pval_id, pval_id]
  by_cases h1 : k < x
  · simp [h1]
  · by_cases h2 : k < x + y
    · simp [h1, h2] <;> omega
    · simp [h1, h2]

theorem fv8 : ∀ (x y z : Nat) (f : Perm x) (g : Perm y) (h : Perm z),
    reidx Perm (Nat.add_assoc x y z) (Perm.tensor (Perm.tensor f g) h) = Perm.tensor f (Perm.tensor g h) := by
  intro x y z f g h
  apply pval_ext
  intro k
  rw [pval_reidx, pval_tensor, pval_tensor, pval_tensor, pval_tensor]
  by_cases h1 : k < x
  · simp [h1, show k < x + y by omega, show k < x + y + z by omega]
  · by_cases h2 : k < x + y
    · simp [h1, h2, show k - x < y by omega, show k < x + y + z by omega, show k < x + (y + z) by omega]
    · by_cases h3 : k < x + y + z
      · simp [h1, h2, h3, show ¬ k - x < y by omega, show k - x < y + z by omega,
          show k - (x + y) = k - x - y by omega, show k < x + (y + z) by omega] <;> omega
      · simp [h1, h2, h3, show ¬ k - x < y by omega, show ¬ k - x < y + z by omega,
          show ¬ k < x + (y + z) by omega] <;> omega

theorem fv9 : ∀ (x : Nat) (f : Perm x), reidx Perm (Nat.zero_add x) (Perm.tensor (Perm.id 0) f) = f := by
  intro x f
  apply pval_ext
  intro k
  rw [pval_reidx, pval_tensor]
  by_cases h : k < x
  · simp [h]
  · simp [h, pval_ge f k h]

theorem fv10 : ∀ (x : Nat) (f : Perm x), reidx Perm (Nat.add_zero x) (Perm.tensor f (Perm.id 0)) = f := by
  intro x f
  apply pval_ext
  intro k
  rw [pval_reidx, pval_tensor]
  by_cases h : k < x
  · simp [h]
  · simp [h, pval_ge f k h]

theorem catFinValid : IsValidMonoidalGroupoid FinBijCat := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fv6, fv7, fv8, fv9, fv10⟩
  · intro x f; apply perm_ext; intro i; rfl
  · intro x f; apply perm_ext; intro i; rfl
  · intro x f g h; apply perm_ext; intro i; rfl
  · intro x f; apply perm_ext; intro i
    show (f.invFun (f.toFun i)).val = i.val
    rw [f.left_inv]
  · intro x f; apply perm_ext; intro i
    show (f.toFun (f.invFun i)).val = i.val
    rw [f.right_inv]

theorem fb1 : ∀ (x y : Nat) (f : Perm x) (g : Perm y),
    Perm.comp (reidx Perm (Nat.add_comm y x) (Perm.tensor g f)) (Perm.blockSwap x y) =
      Perm.comp (Perm.blockSwap x y) (Perm.tensor f g) := by
  intro x y f g
  apply pval_ext
  intro k
  rw [pval_comp, pval_comp, pval_reidx, pval_swap, pval_tensor, pval_tensor, pval_swap]
  by_cases h1 : k < x
  · have := pval_lt f k h1
    simp [h1, this, show ¬ k + y < y by omega, show k + y < y + x by omega]
    omega
  · by_cases h2 : k < x + y
    · have := pval_lt g (k - x) (by omega)
      simp [h1, h2, show k - x < y by omega, show ¬ x + pval g (k - x) < x by omega,
        show x + pval g (k - x) < x + y by omega]
    · simp [h1, h2, show ¬ k < y by omega, show ¬ k < y + x by omega]

theorem fb2 : ∀ (x y z : Nat) (h1 : y + (x + z) = x + (y + z)),
    Perm.blockSwap x (y + z) =
      Perm.comp (reidx Perm h1 (Perm.tensor (Perm.id y) (Perm.blockSwap x z)))
        (reidx Perm (Nat.add_assoc x y z) (Perm.tensor (Perm.blockSwap x y) (Perm.id z))) := by
  intro x y z h1
  apply pval_ext
  intro k
  rw [pval_comp, pval_reidx, pval_reidx, pval_swap, pval_tensor, pval_tensor, pval_swap, pval_swap,
    pval_id, pval_id]
  by_cases a1 : k < x
  · simp [a1, show k < x + y by omega, show ¬ k + y < y by omega, show k + y - y < x by omega,
      show k + y < y + (x + z) by omega, show k < x + (y + z) by omega, show k + y - y = k by omega] <;> omega
  · by_cases a2 : k < x + y
    · simp [a1, a2, show k - x < y by omega, show k < x + (y + z) by omega] <;> omega
    · by_cases a3 : k < x + (y + z)
      · simp [a1, a2, a3, show k < x + y + z by omega, show x + y + (k - (x + y)) = k by omega,
          show ¬ k < y by omega, show k < y + (x + z) by omega, show ¬ k - y < x by omega,
          show k - y < x + z by omega] <;> omega
      · simp [a1, a2, a3, show ¬ k < x + y + z by omega, show ¬ k < y by omega,
          show ¬ k < y + (x + z) by omega] <;> omega

theorem fb3 : ∀ (x y z : Nat) (h1 : x + z + y = x + y + z),
    Perm.blockSwap (x + y) z =
      Perm.comp (reidx Perm h1 (Perm.tensor (Perm.blockSwap x z) (Perm.id y)))
        (reidx Perm (Nat.add_assoc x y z).symm (Perm.tensor (Perm.id x) (Perm.blockSwap y z))) := by
  intro x y z h1
  apply pval_ext
  intro k
  rw [pval_comp, pval_reidx, pval_reidx, pval_swap, pval_tensor, pval_tensor, pval_swap, pval_swap,
    pval_id, pval_id]
  by_cases a1 : k < x
  · simp [a1, show k < x + y by omega, show k < x + z by omega, show k < x + y + z by omega,
      show k < x + z + y by omega] <;> omega
  · by_cases a2 : k < x + y
    · simp [a1, a2, show k - x < y by omega, show k - x < y + z by omega, show k < x + (y + z) by omega,
        show ¬ x + (k - x + z) < x by omega, show ¬ x + (k - x + z) < x + z by omega,
        show x + (k - x + z) < x + z + y by omega, show k < x + y + z by omega] <;> omega
    · by_cases a3 : k < x + y + z
      · simp [a1, a2, a3, show ¬ k - x < y by omega, show k - x < y + z by omega,
          show x + (k - x - y) < x + z by omega, show k < x + (y + z) by omega,
          show ¬ x + (k - x - y) < x by omega] <;> omega
      · simp [a1, a2, a3, show ¬ k - x < y by omega, show ¬ k - x < y + z by omega,
          show ¬ k < x + z by omega, show ¬ k < x + z + y by omega, show ¬ k < x + (y + z) by omega] <;> omega

theorem fsym : ∀ (x y : Nat),
    Perm.comp (reidx Perm (Nat.add_comm y x) (Perm.blockSwap y x)) (Perm.blockSwap x y) = Perm.id (x + y) := by
  intro x y
  apply pval_ext
  intro k
  rw [pval_comp, pval_reidx, pval_swap, pval_swap, pval_id]
  by_cases a1 : k < x
  · simp [a1, show ¬ k + y < y by omega, show k + y < y + x by omega]
  · by_cases a2 : k < x + y
    · simp [a1, a2, show k - x < y by omega]; omega
    · simp [a1, a2, show ¬ k < y by omega, show ¬ k < y + x by omega]

theorem catFin : IsValidMonoidalGroupoid FinBijCat ∧ IsBraided FinBijCat ∧ IsSymmetric FinBijCat :=
  ⟨catFinValid, ⟨fb1, fun x y z => fb2 x y z _, fun x y z => fb3 x y z _⟩, fsym⟩

end OMA.S_mo_403448.D216

namespace OMA.S_mo_403448.D216
open OMA.S_mo_403448

/-! writhe -/

theorem writhe_app {n : Nat} : ∀ (u v : BraidWord n),
    braidWordWrithe (u ++ v) = braidWordWrithe u + braidWordWrithe v := by
  intro u v
  induction u with
  | nil => show braidWordWrithe v = 0 + braidWordWrithe v; omega
  | cons p u ih =>
    obtain ⟨i, s⟩ := p
    cases s
    · show -1 + braidWordWrithe (u ++ v) = (-1 + braidWordWrithe u) + braidWordWrithe v
      rw [ih]; omega
    · show 1 + braidWordWrithe (u ++ v) = (1 + braidWordWrithe u) + braidWordWrithe v
      rw [ih]; omega

theorem writhe_map {m n : Nat} (f : Fin (m - 1) × Bool → Fin (n - 1) × Bool) (hf : ∀ p, (f p).2 = p.2) :
    ∀ (w : BraidWord m), braidWordWrithe (w.map f) = braidWordWrithe w := by
  intro w
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i, s⟩ := p
    have e := hf (i, s)
    show braidWordWrithe (f (i, s) :: w.map f) = braidWordWrithe ((i, s) :: w)
    rcases hfp : f (i, s) with ⟨j, t⟩
    rw [hfp] at e
    dsimp only at e
    subst e
    cases t
    · show -1 + braidWordWrithe (w.map f) = -1 + braidWordWrithe w; rw [ih]
    · show 1 + braidWordWrithe (w.map f) = 1 + braidWordWrithe w; rw [ih]

theorem writhe_spw {n : Nat} (k : Nat) : ∀ (b : Nat) (h : k + b < n),
    braidWordWrithe (singlePassWord k b h) = (b : Int) := by
  intro b
  induction b with
  | zero => intro _; rfl
  | succ b ih =>
    intro h
    show 1 + braidWordWrithe (singlePassWord k b (by omega)) = ((b + 1 : Nat) : Int)
    rw [ih]; omega

theorem writhe_bbw : ∀ (a b : Nat), braidWordWrithe (blockBraidWord a b) = (a : Int) * (b : Int) := by
  intro a
  induction a with
  | zero => intro b; show (0 : Int) = (0 : Nat) * (b : Int); simp
  | succ a ih =>
    intro b
    show braidWordWrithe (singlePassWord 0 b _ ++ (blockBraidWord a b).map _) = _
    rw [writhe_app, writhe_spw, writhe_map _ ?hf, ih]
    case hf => intro p; rfl
    simp [Int.add_mul]
    omega

/-! underlying permutations -/

theorem bp_app {n : Nat} : ∀ (u v : BraidWord n),
    braidWordToPerm (u ++ v) = Perm.comp (braidWordToPerm u) (braidWordToPerm v) := by
  intro u v
  induction u with
  | nil => apply perm_ext; intro i; rfl
  | cons p u ih =>
    obtain ⟨i, s⟩ := p
    show Perm.comp (adjTransp i) (braidWordToPerm (u ++ v)) = _
    rw [ih]
    apply perm_ext; intro x; rfl

theorem pval_adj {n : Nat} (i : Fin (n - 1)) (k : Nat) :
    pval (adjTransp i) k = if k = i.val then i.val + 1 else if k = i.val + 1 then i.val else k := by
  have hi := i.isLt
  by_cases hk : k < n
  · unfold pval
    rw [dif_pos hk]
    show (if (⟨k, hk⟩ : Fin n).val = i.val then (⟨i.val + 1, _⟩ : Fin n)
      else if (⟨k, hk⟩ : Fin n).val = i.val + 1 then ⟨i.val, _⟩ else ⟨k, hk⟩).val = _
    by_cases h1 : k = i.val
    · simp [h1]
    · by_cases h2 : k = i.val + 1
      · simp [h2]
      · simp [h1, h2]
  · rw [pval_ge _ _ hk, if_neg (by omega), if_neg (by omega)]

theorem pval_shift {m n : Nat} (o : Nat) (hmn : o + m ≤ n)
    (f : Fin (m - 1) × Bool → Fin (n - 1) × Bool) (hf : ∀ p, ((f p).1).val = o + p.1.val) :
    ∀ (w : BraidWord m) (k : Nat), pval (braidWordToPerm (w.map f)) k =
      if k < o then k else if k < o + m then o + pval (braidWordToPerm w) (k - o) else k := by
  intro w
  induction w with
  | nil =>
    intro k
    show pval (Perm.id n) k = _
    rw [pval_id]
    by_cases h1 : k < o
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : k < o + m
      · rw [if_pos h2]; show k = o + pval (Perm.id m) (k - o); rw [pval_id]; omega
      · rw [if_neg h2]
  | cons p w ih =>
    intro k
    show pval (Perm.comp (adjTransp (f p).1) (braidWordToPerm (w.map f))) k =
      if k < o then k else if k < o + m then o + pval (Perm.comp (adjTransp p.1) (braidWordToPerm w)) (k - o) else k
    rw [pval_comp, pval_comp, ih, pval_adj, pval_adj, hf]
    have hp := p.1.isLt
    by_cases h1 : k < o
    · simp [h1, show k ≠ o + p.1.val by omega, show k ≠ o + p.1.val + 1 by omega]
    · by_cases h2 : k < o + m
      · have hv := pval_lt (braidWordToPerm w) (k - o) (by omega)
        simp [h1, h2]
        by_cases h3 : pval (braidWordToPerm w) (k - o) = p.1.val
        · simp [h3] <;> omega
        · by_cases h4 : pval (braidWordToPerm w) (k - o) = p.1.val + 1
          · simp [h4] <;> omega
          · simp [h3, h4] <;> omega
      · simp [h1, h2, show k ≠ o + p.1.val by omega, show k ≠ o + p.1.val + 1 by omega]

theorem bp_tensor {a b : Nat} (u : BraidWord a) (v : BraidWord b) :
    braidWordToPerm (braidWordTensor u v) = Perm.tensor (braidWordToPerm u) (braidWordToPerm v) := by
  apply pval_ext
  intro k
  unfold braidWordTensor
  rw [bp_app, pval_comp, pval_shift a (Nat.le_refl _) _ (fun _ => rfl),
    pval_shift 0 (by omega) _ (fun p => by simp), pval_tensor]
  by_cases h1 : k < a
  · simp [h1]
  · by_cases h2 : k < a + b
    · have hv := pval_lt (braidWordToPerm v) (k - a) (by omega)
      simp [h1, h2] <;> omega
    · simp [h1, h2] <;> omega

theorem pval_spw0 {n : Nat} : ∀ (b : Nat) (h : 0 + b < n) (k : Nat),
    pval (braidWordToPerm (singlePassWord 0 b h)) k = if k = 0 then b else if k ≤ b then k - 1 else k := by
  intro b
  induction b with
  | zero => intro h k; show pval (Perm.id n) k = _; rw [pval_id]; by_cases h0 : k = 0 <;> simp [h0] <;> omega
  | succ b ih =>
    intro h k
    show pval (Perm.comp (adjTransp ⟨0 + b, by omega⟩) (braidWordToPerm (singlePassWord 0 b (by omega)))) k = _
    rw [pval_comp, ih, pval_adj]
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases h1 : k ≤ b
      · simp [h0, h1, show k ≤ b + 1 by omega, show k - 1 ≠ b by omega, show k ≠ b + 2 by omega,
          show k - 1 ≠ b + 1 by omega] <;> omega
      · by_cases h2 : k = b + 1
        · simp [h0, h1, h2]
        · simp [h0, h1, h2, show ¬ k ≤ b + 1 by omega] <;> omega

theorem bp_bbw : ∀ (a b : Nat), braidWordToPerm (blockBraidWord a b) = Perm.blockSwap a b := by
  intro a
  induction a with
  | zero =>
    intro b
    apply pval_ext; intro k
    show pval (Perm.id (0 + b)) k = _
    rw [pval_id, pval_swap]
    by_cases h0 : k < 0 + b <;> simp [h0] <;> omega
  | succ a ih =>
    intro b
    apply pval_ext; intro k
    show pval (braidWordToPerm (singlePassWord 0 b _ ++ (blockBraidWord a b).map _)) k = _
    rw [bp_app, pval_comp, pval_shift 1 (by omega) _ (fun p => by simp; omega), ih, pval_swap, pval_swap,
      pval_spw0]
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases h1 : k < a + 1
      · simp [h0, h1, show 0 < k by omega, show k - 1 < a by omega, show k < 1 + (a + b) by omega,
          show ¬ (1 + (k - 1 + b) ≤ b) by omega, show 1 + (k - 1 + b) ≠ 0 by omega] <;> omega
      · by_cases h2 : k < a + 1 + b
        · simp [h0, h1, h2, show ¬ k - 1 < a by omega, show k < 1 + (a + b) by omega,
            show k - 1 < a + b by omega, show 1 + (k - 1 - a) ≤ b by omega,
            show 1 + (k - 1 - a) ≠ 0 by omega] <;> omega
        · simp [h0, h1, h2, show ¬ k < 1 + (a + b) by omega, show ¬ k ≤ b by omega] <;> omega

end OMA.S_mo_403448.D216

namespace OMA.S_mo_403448.D216
open OMA.S_mo_403448

def S : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => S n f + f n

theorem S_congr : ∀ {n : Nat} {f g : Nat → Int}, (∀ k, k < n → f k = g k) → S n f = S n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show S n f + f n = S n g + g n
    rw [S_congr (fun k hk => h k (by omega)), h n (by omega)]

theorem S_add : ∀ (n : Nat) (f g : Nat → Int), S n (fun k => f k + g k) = S n f + S n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show S n (fun k => f k + g k) + (f n + g n) = (S n f + f n) + (S n g + g n)
    rw [S_add n f g]; omega

theorem S_zero : ∀ (n : Nat), S n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by show S n (fun _ => 0) + 0 = 0; rw [S_zero n]; rfl

theorem S_mul : ∀ (n : Nat) (c : Int) (f : Nat → Int), S n (fun k => c * f k) = c * S n f
  | 0, c, _ => by show (0 : Int) = c * 0; rw [Int.mul_zero]
  | n + 1, c, f => by
    show S n (fun k => c * f k) + c * f n = c * (S n f + f n)
    rw [S_mul n c f, Int.mul_add]

theorem S_comm : ∀ (n m : Nat) (f : Nat → Nat → Int),
    S n (fun i => S m (fun j => f i j)) = S m (fun j => S n (fun i => f i j))
  | 0, m, f => by show (0 : Int) = S m (fun j => 0); rw [S_zero]
  | n + 1, m, f => by
    show S n (fun i => S m (fun j => f i j)) + S m (fun j => f n j) = _
    rw [S_comm n m f, ← S_add]
    rfl

theorem S_delta : ∀ (n j : Nat) (c : Int), S n (fun k => if k = j then c else 0) = if j < n then c else 0
  | 0, j, c => by simp [S]
  | n + 1, j, c => by
    show S n (fun k => if k = j then c else 0) + (if n = j then c else 0) = _
    rw [S_delta n j c]
    by_cases h1 : j < n
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega), Int.add_zero]
    · by_cases h2 : n = j
      · rw [if_neg h1, if_pos h2, if_pos (by omega), Int.zero_add]
      · rw [if_neg h1, if_neg h2, if_neg (by omega)]; rfl

theorem S_split : ∀ (a b : Nat) (f : Nat → Int), S (a + b) f = S a f + S b (fun k => f (a + k))
  | a, 0, f => by show S a f = S a f + 0; omega
  | a, b + 1, f => by
    show S (a + b) f + f (a + b) = S a f + (S b (fun k => f (a + k)) + f (a + b))
    rw [S_split a b f]; omega

theorem S_const : ∀ (n : Nat) (c : Int), S n (fun _ => c) = (n : Int) * c
  | 0, c => by show (0 : Int) = (0 : Nat) * c; simp
  | n + 1, c => by
    show S n (fun _ => c) + c = ((n + 1 : Nat) : Int) * c
    rw [S_const n c]; simp [Int.add_mul]

theorem S_mod2 : ∀ (n : Nat) (f g : Nat → Int), (∀ k, k < n → (f k - g k) % 2 = 0) → (S n f - S n g) % 2 = 0
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show (S n f + f n - (S n g + g n)) % 2 = 0
    have h1 := S_mod2 n f g (fun k hk => h k (by omega))
    have h2 := h n (by omega)
    omega

/-! inverse permutation values -/

theorem pval_inv_left {n : Nat} (σ : Perm n) (k : Nat) (hk : k < n) : pval (Perm.inv σ) (pval σ k) = k := by
  have e : pval σ k = (σ.toFun ⟨k, hk⟩).val := pval_fin σ ⟨k, hk⟩
  rw [e, pval_fin (Perm.inv σ) (σ.toFun ⟨k, hk⟩)]
  show (σ.invFun (σ.toFun ⟨k, hk⟩)).val = k
  rw [σ.left_inv]

theorem pval_inv_right {n : Nat} (σ : Perm n) (k : Nat) (hk : k < n) : pval σ (pval (Perm.inv σ) k) = k := by
  have e : pval (Perm.inv σ) k = (σ.invFun ⟨k, hk⟩).val := pval_fin (Perm.inv σ) ⟨k, hk⟩
  rw [e, pval_fin σ (σ.invFun ⟨k, hk⟩), σ.right_inv]

theorem pval_inj {n : Nat} (σ : Perm n) {a b : Nat} (ha : a < n) (hb : b < n) (h : pval σ a = pval σ b) : a = b := by
  rw [← pval_inv_left σ a ha, ← pval_inv_left σ b hb, h]

theorem S_perm {n : Nat} (σ : Perm n) (f : Nat → Int) : S n (fun k => f (pval σ k)) = S n f := by
  have e1 : S n (fun k => f (pval σ k)) = S n (fun k => S n (fun j => if j = pval σ k then f j else 0)) := by
    apply S_congr
    intro k hk
    have := S_delta n (pval σ k) (f (pval σ k))
    rw [if_pos (pval_lt σ k hk)] at this
    rw [← this]
    apply S_congr
    intro j _
    by_cases h : j = pval σ k
    · rw [if_pos h, if_pos h, h]
    · rw [if_neg h, if_neg h]
  rw [e1, S_comm]
  apply S_congr
  intro j hj
  have e2 : S n (fun k => if j = pval σ k then f j else 0) = S n (fun k => if k = pval (Perm.inv σ) j then f j else 0) := by
    apply S_congr
    intro k hk
    by_cases h : j = pval σ k
    · rw [if_pos h, if_pos (by rw [h, pval_inv_left σ k hk])]
    · rw [if_neg h, if_neg (by intro h'; apply h; rw [h', pval_inv_right σ j hj])]
  rw [e2, S_delta, if_pos (pval_lt _ j hj)]

/-! parity -/

def odd (x : Int) : Bool := decide (x % 2 ≠ 0)

theorem odd_add (x y : Int) : odd (x + y) = xor (odd x) (odd y) := xorParity x y

theorem odd_eq_of_mod (x y : Int) (h : (x - y) % 2 = 0) : odd x = odd y := by
  unfold odd
  rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hx | hx <;> simp [hx] <;> omega

def cnt {n : Nat} (σ : Perm n) : Int :=
  S n (fun i => S n (fun j => if i < j ∧ pval σ j < pval σ i then 1 else 0))

theorem row_eq {n : Nat} (σ : Perm n) (i : Fin n) : ∀ k : Nat,
    invParityRow σ i k = odd (S k (fun j => if j < n ∧ i.val < j ∧ pval σ j < pval σ i.val then 1 else 0)) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show (if h : k < n then (if i.val < k ∧ (σ.toFun ⟨k, h⟩).val < (σ.toFun i).val then
        !(invParityRow σ i k) else invParityRow σ i k) else invParityRow σ i k) =
      odd (S k _ + (if k < n ∧ i.val < k ∧ pval σ k < pval σ i.val then 1 else 0))
    rw [odd_add, ← ih]
    by_cases hk : k < n
    · rw [dif_pos hk]
      have e1 : pval σ k = (σ.toFun ⟨k, hk⟩).val := pval_fin σ ⟨k, hk⟩
      have e2 : pval σ i.val = (σ.toFun i).val := pval_fin σ i
      rw [e1, e2]
      by_cases hc : i.val < k ∧ (σ.toFun ⟨k, hk⟩).val < (σ.toFun i).val
      · rw [if_pos hc, if_pos ⟨hk, hc⟩]
        cases invParityRow σ i k <;> rfl
      · rw [if_neg hc, if_neg (fun h => hc h.2)]
        cases invParityRow σ i k <;> rfl
    · rw [dif_neg hk, if_neg (fun h => hk h.1)]
      cases invParityRow σ i k <;> rfl

theorem aux_eq {n : Nat} (σ : Perm n) : ∀ k : Nat, k ≤ n →
    invParityAux σ k = odd (S k (fun i => S n (fun j => if i < j ∧ pval σ j < pval σ i then 1 else 0))) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    show (if h : k < n then xor (invParityRow σ ⟨k, h⟩ n) (invParityAux σ k) else invParityAux σ k) =
      odd (S k _ + S n (fun j => if k < j ∧ pval σ j < pval σ k then 1 else 0))
    rw [dif_pos (by omega), ih (by omega), row_eq, odd_add, Bool.xor_comm]
    congr 2
    apply S_congr
    intro j hj
    by_cases h : k < j ∧ pval σ j < pval σ k
    · rw [if_pos ⟨hj, h⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.2), if_neg h]

theorem sign_cnt {n : Nat} (σ : Perm n) : permSign σ = odd (cnt σ) := aux_eq σ n (Nat.le_refl _)

/-! S1: sign of a composite -/

theorem doubling {n : Nat} (G : Nat → Nat → Int) (hs : ∀ i j, i < n → j < n → G i j = G j i)
    (hd : ∀ i, i < n → G i i = 0) :
    S n (fun i => S n (fun j => G i j)) = 2 * S n (fun i => S n (fun j => if i < j then G i j else 0)) := by
  have split : ∀ i, i < n → S n (fun j => G i j) =
      S n (fun j => if i < j then G i j else 0) + S n (fun j => if j < i then G i j else 0) := by
    intro i hi
    rw [← S_add]
    apply S_congr
    intro j hj
    by_cases h1 : i < j
    · rw [if_pos h1, if_neg (by omega)]; omega
    · by_cases h2 : j < i
      · rw [if_neg h1, if_pos h2]; omega
      · have : j = i := by omega
        subst this
        rw [if_neg h1, hd j hi]; rfl
  rw [S_congr split, S_add, S_comm n n (fun i j => if j < i then G i j else 0)]
  have e : S n (fun j => S n (fun i => if j < i then G i j else 0)) =
      S n (fun i => S n (fun j => if i < j then G i j else 0)) := by
    apply S_congr; intro i hi; apply S_congr; intro j hj
    by_cases h : i < j
    · rw [if_pos h, if_pos h, hs j i hj hi]
    · rw [if_neg h, if_neg h]
  rw [e]; omega

theorem sign_comp {n : Nat} (σ τ : Perm n) : permSign (Perm.comp σ τ) = xor (permSign σ) (permSign τ) := by
  rw [sign_cnt, sign_cnt, sign_cnt, ← odd_add]
  -- F(a,b) = [a ≠ b ∧ ((b < a) ≠ (σ b < σ a))]
  let F : Nat → Nat → Int := fun a b =>
    if a ≠ b ∧ (decide (b < a) ≠ decide (pval σ b < pval σ a)) then 1 else 0
  have hFs : ∀ a b, a < n → b < n → F a b = F b a := by
    intro a b ha hb
    show (if a ≠ b ∧ (decide (b < a) ≠ decide (pval σ b < pval σ a)) then (1 : Int) else 0) =
      (if b ≠ a ∧ (decide (a < b) ≠ decide (pval σ a < pval σ b)) then 1 else 0)
    by_cases hab : a = b
    · subst hab; simp
    · have hne : pval σ a ≠ pval σ b := fun h => hab (pval_inj σ ha hb h)
      by_cases h1 : b < a <;> by_cases h2 : pval σ b < pval σ a <;>
        simp [hab, Ne.symm hab, h1, h2, show (a < b) ↔ ¬ b < a by omega,
          show (pval σ a < pval σ b) ↔ ¬ pval σ b < pval σ a by omega]
  have hFd : ∀ a, F a a = 0 := fun a => by simp [F]
  -- Step 1: termwise congruence
  have step1 : (cnt (Perm.comp σ τ) + cnt τ -
      S n (fun i => S n (fun j => if i < j then F (pval τ i) (pval τ j) else 0))) % 2 = 0 := by
    unfold cnt
    rw [← S_add]
    apply S_mod2
    intro i hi
    rw [← S_add]
    apply S_mod2
    intro j hj
    rw [pval_comp, pval_comp]
    by_cases hij : i < j
    · have hne : pval τ i ≠ pval τ j := fun h => by have := pval_inj τ hi hj h; omega
      simp only [hij, true_and, if_true]
      show ((if pval σ (pval τ j) < pval σ (pval τ i) then (1 : Int) else 0) +
          (if pval τ j < pval τ i then 1 else 0) -
          (if pval τ i ≠ pval τ j ∧ (decide (pval τ j < pval τ i) ≠ decide (pval σ (pval τ j) < pval σ (pval τ i)))
            then 1 else 0)) % 2 = 0
      by_cases c1 : pval σ (pval τ j) < pval σ (pval τ i) <;> by_cases c2 : pval τ j < pval τ i <;>
        simp [c1, c2, hne]
    · simp [hij]
  -- Step 2: reindex by τ
  have step2 : S n (fun i => S n (fun j => if i < j then F (pval τ i) (pval τ j) else 0)) =
      S n (fun i => S n (fun j => if i < j then F i j else 0)) := by
    have d1 := doubling (n := n) (fun i j => F (pval τ i) (pval τ j))
      (fun i j hi hj => hFs _ _ (pval_lt τ i hi) (pval_lt τ j hj)) (fun i _ => hFd _)
    have d2 := doubling (n := n) F hFs (fun i _ => hFd i)
    have e : S n (fun i => S n (fun j => F (pval τ i) (pval τ j))) = S n (fun i => S n (fun j => F i j)) := by
      rw [S_perm τ (fun a => S n (fun j => F a (pval τ j)))]
      apply S_congr; intro i _
      exact S_perm τ (fun b => F i b)
    rw [e, d2] at d1
    omega
  -- Step 3: the reference count is cnt σ
  have step3 : S n (fun i => S n (fun j => if i < j then F i j else 0)) = cnt σ := by
    unfold cnt
    apply S_congr; intro i _; apply S_congr; intro j _
    by_cases hij : i < j
    · have hne : i ≠ j := by omega
      by_cases c : pval σ j < pval σ i
      · simp [F, hij, hne, c, show ¬ j < i by omega]
      · simp [F, hij, hne, c, show ¬ j < i by omega]
    · simp [hij]
  rw [step2, step3] at step1
  apply odd_eq_of_mod
  omega

/-! S2-S5 -/

theorem cnt_id (n : Nat) : cnt (Perm.id n) = 0 := by
  have h : ∀ i j : Nat, (if i < j ∧ pval (Perm.id n) j < pval (Perm.id n) i then (1 : Int) else 0) = 0 := by
    intro i j; rw [pval_id, pval_id, if_neg (by omega)]
  unfold cnt
  simp only [h, S_zero]

theorem adj_iff {n : Nat} (i : Fin (n - 1)) (p q : Nat) :
    (p < q ∧ pval (adjTransp i) q < pval (adjTransp i) p) ↔ (p = i.val ∧ q = i.val + 1) := by
  rw [pval_adj, pval_adj]
  by_cases hp1 : p = i.val <;> by_cases hp2 : p = i.val + 1 <;> by_cases hq1 : q = i.val <;>
    by_cases hq2 : q = i.val + 1 <;> simp [hp1, hp2, hq1, hq2] <;> omega

theorem cnt_adj {n : Nat} (i : Fin (n - 1)) : cnt (adjTransp i) = 1 := by
  have hi := i.isLt
  unfold cnt
  have e : ∀ p, p < n → S n (fun q => if p < q ∧ pval (adjTransp i) q < pval (adjTransp i) p then 1 else 0) =
      S n (fun q => if q = i.val + 1 then (if p = i.val then 1 else 0) else 0) := by
    intro p _
    apply S_congr; intro q _
    by_cases h : p = i.val ∧ q = i.val + 1
    · rw [if_pos ((adj_iff i p q).2 h), if_pos h.2, if_pos h.1]
    · rw [if_neg (fun h' => h ((adj_iff i p q).1 h'))]
      by_cases hq : q = i.val + 1
      · rw [if_pos hq, if_neg (fun hp => h ⟨hp, hq⟩)]
      · rw [if_neg hq]
  rw [S_congr e]
  have e2 : ∀ p, p < n → S n (fun q => if q = i.val + 1 then (if p = i.val then (1 : Int) else 0) else 0) =
      (if p = i.val then 1 else 0) := by
    intro p _
    rw [S_delta, if_pos (by omega)]
  rw [S_congr e2, S_delta, if_pos (by omega)]

theorem cnt_tensor {a b : Nat} (σ : Perm a) (τ : Perm b) : cnt (Perm.tensor σ τ) = cnt σ + cnt τ := by
  unfold cnt
  rw [S_split]
  congr 1
  · apply S_congr; intro i hi
    rw [S_split]
    have hσi := pval_lt σ i hi
    have z : S b (fun k => if i < a + k ∧ pval (Perm.tensor σ τ) (a + k) < pval (Perm.tensor σ τ) i then (1 : Int) else 0) = 0 := by
      have t : ∀ k, k < b → (if i < a + k ∧ pval (Perm.tensor σ τ) (a + k) < pval (Perm.tensor σ τ) i then (1 : Int) else 0) = 0 := by
        intro k hk
        rw [pval_tensor, pval_tensor, if_pos hi, if_neg (show ¬ a + k < a by omega),
          if_pos (show a + k < a + b by omega), if_neg (by omega)]
      rw [S_congr t, S_zero]
    rw [z, Int.add_zero]
    apply S_congr; intro j hj
    rw [pval_tensor, pval_tensor, if_pos hi, if_pos hj]
  · apply S_congr; intro k hk
    rw [S_split]
    have z : S a (fun j => if a + k < j ∧ pval (Perm.tensor σ τ) j < pval (Perm.tensor σ τ) (a + k) then (1 : Int) else 0) = 0 := by
      have t : ∀ j, j < a → (if a + k < j ∧ pval (Perm.tensor σ τ) j < pval (Perm.tensor σ τ) (a + k) then (1 : Int) else 0) = 0 := by
        intro j hj; rw [if_neg (by omega)]
      rw [S_congr t, S_zero]
    rw [z, Int.zero_add]
    apply S_congr; intro l hl
    rw [pval_tensor, pval_tensor, if_neg (show ¬ a + l < a by omega), if_pos (show a + l < a + b by omega),
      if_neg (show ¬ a + k < a by omega), if_pos (show a + k < a + b by omega),
      Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    by_cases h : k < l ∧ pval τ l < pval τ k
    · rw [if_pos ⟨by omega, by omega⟩, if_pos h]
    · rw [if_neg (fun h' => h ⟨by omega, by omega⟩), if_neg h]

theorem cnt_swap (a b : Nat) : cnt (Perm.blockSwap a b) = (a : Int) * (b : Int) := by
  unfold cnt
  rw [S_split]
  have h1 : ∀ i, i < a → S (a + b) (fun j => if i < j ∧ pval (Perm.blockSwap a b) j < pval (Perm.blockSwap a b) i then 1 else 0) = b := by
    intro i hi
    rw [S_split]
    have t1 : ∀ j, j < a → (if i < j ∧ pval (Perm.blockSwap a b) j < pval (Perm.blockSwap a b) i then (1 : Int) else 0) = 0 := by
      intro j hj
      rw [pval_swap, pval_swap, if_pos hi, if_pos hj, if_neg (by omega)]
    have t2 : ∀ k, k < b → (if i < a + k ∧ pval (Perm.blockSwap a b) (a + k) < pval (Perm.blockSwap a b) i then (1 : Int) else 0) = 1 := by
      intro k hk
      rw [pval_swap, pval_swap, if_pos hi, if_neg (show ¬ a + k < a by omega), if_pos (show a + k < a + b by omega),
        if_pos (by omega)]
    rw [S_congr t1, S_zero, S_congr t2, S_const]; omega
  have h2 : ∀ i, i < b → S (a + b) (fun j => if a + i < j ∧ pval (Perm.blockSwap a b) j < pval (Perm.blockSwap a b) (a + i) then 1 else 0) = 0 := by
    intro i hi
    have t : ∀ j, j < a + b → (if a + i < j ∧ pval (Perm.blockSwap a b) j < pval (Perm.blockSwap a b) (a + i) then (1 : Int) else 0) = 0 := by
      intro j hj
      rw [pval_swap, pval_swap, if_neg (show ¬ a + i < a by omega), if_pos (show a + i < a + b by omega)]
      by_cases hj1 : j < a
      · rw [if_neg (by omega)]
      · rw [if_neg hj1, if_pos hj, if_neg (by omega)]
    rw [S_congr t, S_zero]
  rw [S_congr h1, S_congr h2, S_const, S_zero]; omega

end OMA.S_mo_403448.D216

namespace OMA.S_mo_403448.D216
open OMA.S_mo_403448

theorem writhe_tensor {a b : Nat} (u : BraidWord a) (v : BraidWord b) :
    braidWordWrithe (braidWordTensor u v) = braidWordWrithe u + braidWordWrithe v := by
  unfold braidWordTensor
  rw [writhe_app, writhe_map _ ?h1, writhe_map _ ?h2]
  case h1 => intro p; rfl
  case h2 => intro p; rfl

theorem fB2G_comp : ∀ (x : Nat) (f g : Braid x), braidWrithe (braidComp f g) = braidWrithe f + braidWrithe g := by
  intro x
  refine bindAllN (fun u => ?_); refine bindAllN (fun v => ?_)
  exact writhe_app u v

theorem fB2G_tensor : ∀ (x y : Nat) (f : Braid x) (g : Braid y),
    reidx FreeBraided2Grp.Aut (Int.natCast_add x y) (braidWrithe (braidTensor f g)) =
      braidWrithe f + braidWrithe g := by
  intro x y
  refine bindAllN (fun u => ?_); refine bindAllN (fun v => ?_)
  refine (rxB _ _).trans ?_
  exact writhe_tensor u v

theorem fB2G_braid : ∀ (x y : Nat),
    reidx FreeBraided2Grp.Aut (Int.natCast_add x y) (braidWrithe (Quot.mk (BraidRel (x + y)) (blockBraidWord x y))) =
      (x : Int) * (y : Int) := by
  intro x y
  refine (rxB _ _).trans ?_
  exact writhe_bbw x y

theorem fF_comp : ∀ (x : Nat) (f g : Braid x),
    braidToPerm (braidComp f g) = Perm.comp (braidToPerm f) (braidToPerm g) := by
  intro x
  refine bindAllN (fun u => ?_); refine bindAllN (fun v => ?_)
  exact bp_app u v

theorem fF_tensor : ∀ (x y : Nat) (f : Braid x) (g : Braid y),
    braidToPerm (braidTensor f g) = Perm.tensor (braidToPerm f) (braidToPerm g) := by
  intro x y
  refine bindAllN (fun u => ?_); refine bindAllN (fun v => ?_)
  exact bp_tensor u v

theorem sign_id (x : Nat) : permSign (Perm.id x) = false := by
  rw [sign_cnt, cnt_id]; rfl

theorem sign_tensor {a b : Nat} (σ : Perm a) (τ : Perm b) :
    permSign (Perm.tensor σ τ) = xor (permSign σ) (permSign τ) := by
  rw [sign_cnt, sign_cnt, sign_cnt, cnt_tensor, odd_add]

theorem sign_swap (a b : Nat) : permSign (Perm.blockSwap a b) = decide (((a : Int) * (b : Int)) % 2 ≠ 0) := by
  rw [sign_cnt, cnt_swap]; rfl

theorem sign_adj {n : Nat} (i : Fin (n - 1)) : permSign (adjTransp i) = true := by
  rw [sign_cnt, cnt_adj]; rfl

theorem parity_word {n : Nat} : ∀ (w : BraidWord n),
    decide (braidWordWrithe w % 2 ≠ 0) = permSign (braidWordToPerm w) := by
  intro w
  induction w with
  | nil => show decide ((0 : Int) % 2 ≠ 0) = permSign (Perm.id n); rw [sign_id]; rfl
  | cons p w ih =>
    obtain ⟨i, s⟩ := p
    show _ = permSign (Perm.comp (adjTransp i) (braidWordToPerm w))
    rw [sign_comp, sign_adj, ← ih]
    cases s
    · show decide ((-1 + braidWordWrithe w) % 2 ≠ 0) = _
      rw [xorParity]; rfl
    · show decide ((1 + braidWordWrithe w) % 2 ≠ 0) = _
      rw [xorParity]; rfl

theorem functors :
    (IsMonoidalFunctor F_N_to_Z ∧ IsMonoidalFunctor F_N_to_B ∧ IsMonoidalFunctor F_Z_to_B2G ∧
      IsMonoidalFunctor F_B_to_B2G ∧ PreservesBraiding F_B_to_B2G ∧
      IsMonoidalFunctor F_B_to_F ∧ PreservesBraiding F_B_to_F ∧
      IsMonoidalFunctor F_B2G_to_Pic ∧ PreservesBraiding F_B2G_to_Pic ∧
      IsMonoidalFunctor F_F_to_Pic ∧ PreservesBraiding F_F_to_Pic ∧
      MonoidalFunctor.Eqv (MonoidalFunctor.comp F_Z_to_B2G F_N_to_Z)
        (MonoidalFunctor.comp F_B_to_B2G F_N_to_B) ∧
      MonoidalFunctor.Eqv (MonoidalFunctor.comp F_B2G_to_Pic F_B_to_B2G)
        (MonoidalFunctor.comp F_F_to_Pic F_B_to_F)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, fB2G_comp, fB2G_tensor⟩, fB2G_braid,
    ⟨?_, fF_comp, fF_tensor⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  -- F_N_to_Z
  · intro x; rfl
  · intro x f g; rfl
  · intro x y f g; rfl
  -- F_N_to_B
  · intro x; rfl
  · intro x f g; rfl
  · intro x y f g; rfl
  -- F_Z_to_B2G
  · intro x; rfl
  · intro x f g; rfl
  · intro x y f g; exact (rxB _ _).trans rfl
  -- F_B_to_B2G id
  · intro x; rfl
  -- F_B_to_F id
  · intro x; rfl
  -- F_B_to_F braid
  · intro x y; exact bp_bbw x y
  -- F_B2G_to_Pic
  · intro x; rfl
  · intro x f g; exact xorParity f g
  · intro x y f g; exact xorParity f g
  · intro x y; rfl
  -- F_F_to_Pic
  · intro x; exact sign_id x
  · intro x f g; exact sign_comp f g
  · intro x y f g; exact (rxP _ _).trans (sign_tensor f g)
  · intro x y; exact (rxP _ _).trans (sign_swap x y)
  -- squares
  · exact ⟨fun _ => rfl, fun x f => (rxB _ _).trans rfl⟩
  · refine ⟨fun _ => rfl, fun x f => ?_⟩
    refine (rxP _ _).trans ?_
    revert f
    refine bindAllN (fun w => ?_)
    exact parity_word w

end OMA.S_mo_403448.D216

theorem OMA.solution : type_of% @OMA.S_mo_403448.main := by
  refine ⟨OMA.S_mo_403448.D216.catN, OMA.S_mo_403448.D216.catZ,
    ⟨OMA.S_mo_403448.D216.catBraidValid, OMA.S_mo_403448.D216.catBraidBraided⟩,
    OMA.S_mo_403448.D216.catB2G, OMA.S_mo_403448.D216.catFin, OMA.S_mo_403448.D216.catP,
    OMA.S_mo_403448.D216.functors, OMA.S_mo_403448.D216.univ_B2G, OMA.S_mo_403448.D216.univ_Pic,
    fun k A => ⟨OMA.S_mo_403448.D216.g_one k A, OMA.S_mo_403448.D216.g_negone k A⟩,
    fun k q A => OMA.S_mo_403448.D216.g_obstr k q A,
    fun q A => OMA.S_mo_403448.D216.g_collapse q A,
    OMA.S_mo_403448.D216.lost_braided, OMA.S_mo_403448.D216.lost_not_ord,
    OMA.S_mo_403448.D216.lost_not_super⟩


