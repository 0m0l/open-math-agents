
import OMAStatements.S_mo_85855
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_85855

namespace OMA.X196w3

def zv {n : Nat} (x : QElem n) : ZMod (qHalfOrder n) := (x.idx.val : ZMod (qHalfOrder n))

theorem two_h (n : Nat) : ((qQuarterOrder n : ZMod (qHalfOrder n)) + qQuarterOrder n) = 0 := by
  unfold qQuarterOrder qHalfOrder
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n - 1 = 0 := by omega
    rw [this, pow_zero]; exact Subsingleton.elim _ _
  · have : 2 ^ (n - 2) + 2 ^ (n - 2) = 2 ^ (n - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      simp [pow_succ]; ring
    rw [← Nat.cast_add, this]; exact ZMod.natCast_self _

theorem qext {n : Nat} (x y : QElem n) : x = y ↔ zv x = zv y ∧ x.hasB = y.hasB := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    cases x; cases y
    simp only at h2
    subst h2
    congr 1
    apply Fin.ext
    unfold zv at h1
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    simp only at h1
    rwa [Nat.mod_eq_of_lt (Fin.isLt _), Nat.mod_eq_of_lt (Fin.isLt _)] at h1

theorem zv_mk {n : Nat} (k : Nat) (hk : k < qHalfOrder n) (b : Bool) :
    zv (⟨⟨k, hk⟩, b⟩ : QElem n) = (k : ZMod (qHalfOrder n)) := rfl

theorem cast_mod_sub {m : Nat} (x y : Nat) (hy : y ≤ m) :
    (((x + (m - y)) % m : Nat) : ZMod m) = (x : ZMod m) - y := by
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hy, ZMod.natCast_self]; ring

theorem zv_mul {n : Nat} (x y : QElem n) :
    zv (qMul x y) = (match x.hasB, y.hasB with
      | false, _ => zv x + zv y
      | true, false => zv x - zv y
      | true, true => zv x - zv y + qQuarterOrder n) := by
  rcases x with ⟨⟨i, hi⟩, bx⟩; rcases y with ⟨⟨j, hj⟩, by'⟩
  cases bx <;> cases by' <;> simp only [qMul, zv]
  · rw [ZMod.natCast_mod, Nat.cast_add]
  · rw [ZMod.natCast_mod, Nat.cast_add]
  · rw [cast_mod_sub _ _ hj.le]
  · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_sub hj.le, ZMod.natCast_self]; ring


theorem hasB_mul {n : Nat} (x y : QElem n) : (qMul x y).hasB = xor x.hasB y.hasB := by
  rcases x with ⟨⟨i, hi⟩, bx⟩; rcases y with ⟨⟨j, hj⟩, by'⟩
  cases bx <;> cases by' <;> rfl

theorem zv_inv {n : Nat} (x : QElem n) :
    zv (qInv x) = (if x.hasB then zv x + qQuarterOrder n else - zv x) := by
  rcases x with ⟨⟨i, hi⟩, bx⟩
  cases bx <;> simp only [qInv, zv, if_true, if_false, Bool.false_eq_true]
  · rw [ZMod.natCast_mod, Nat.cast_sub hi.le, ZMod.natCast_self]; ring
  · rw [ZMod.natCast_mod, Nat.cast_add]

theorem hasB_inv {n : Nat} (x : QElem n) : (qInv x).hasB = x.hasB := by
  rcases x with ⟨⟨i, hi⟩, bx⟩; cases bx <;> rfl

theorem zv_one (n : Nat) : zv (qOne n) = 0 := by simp [zv, qOne]
theorem hasB_one (n : Nat) : (qOne n).hasB = false := rfl

theorem q_assoc {n : Nat} (x y z : QElem n) : qMul (qMul x y) z = qMul x (qMul y z) := by
  rw [qext]
  have t := two_h n
  rcases x with ⟨i, bx⟩; rcases y with ⟨j, by'⟩; rcases z with ⟨k, bz⟩
  cases bx <;> cases by' <;> cases bz <;>
    simp only [zv_mul, hasB_mul, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      and_true] <;> first | ring1 | linear_combination t | linear_combination -t


theorem q_one_mul {n : Nat} (x : QElem n) : qMul (qOne n) x = x := by
  rw [qext]; rcases x with ⟨i, bx⟩
  cases bx <;> simp [zv_mul, hasB_mul, zv_one, hasB_one]

theorem q_mul_one {n : Nat} (x : QElem n) : qMul x (qOne n) = x := by
  rw [qext]; rcases x with ⟨i, bx⟩
  cases bx <;> simp [zv_mul, hasB_mul, zv_one, hasB_one]

theorem q_inv_mul {n : Nat} (x : QElem n) : qMul (qInv x) x = qOne n := by
  rw [qext]; have t := two_h n; rcases x with ⟨i, bx⟩
  cases bx <;> simp [zv_mul, hasB_mul, zv_one, hasB_one, zv_inv, hasB_inv] <;>
    first | ring1 | linear_combination t | linear_combination -t

theorem q_mul_inv {n : Nat} (x : QElem n) : qMul x (qInv x) = qOne n := by
  rw [qext]; have t := two_h n; rcases x with ⟨i, bx⟩
  cases bx <;> simp [zv_mul, hasB_mul, zv_one, hasB_one, zv_inv, hasB_inv] <;>
    first | ring1 | linear_combination t | linear_combination -t

instance qGroup (n : Nat) : Group (QElem n) where
  mul := qMul
  one := qOne n
  inv := qInv
  mul_assoc := q_assoc
  one_mul := q_one_mul
  mul_one := q_mul_one
  inv_mul_cancel := q_inv_mul

theorem mul_def {n : Nat} (x y : QElem n) : x * y = qMul x y := rfl
theorem one_def (n : Nat) : (1 : QElem n) = qOne n := rfl
theorem inv_def {n : Nat} (x : QElem n) : x⁻¹ = qInv x := rfl

def qEquiv (n : Nat) : QElem n ≃ Fin (qHalfOrder n) × Bool where
  toFun x := (x.idx, x.hasB)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := rfl
  right_inv p := rfl

instance qFintype (n : Nat) : Fintype (QElem n) := Fintype.ofEquiv _ (qEquiv n).symm

instance qDecEq (n : Nat) : DecidableEq (QElem n) := (qEquiv n).decidableEq

theorem card_q (n : Nat) (hn : 1 ≤ n) : Fintype.card (QElem n) = 2 ^ n := by
  rw [Fintype.card_congr (qEquiv n)]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [Fintype.card_prod, qHalfOrder, pow_succ]


theorem K_add_zero (K : Char2Field) (x : K.carrier) : K.add x K.zero = x := by
  rw [K.add_comm, K.zero_add]

theorem K_right_distrib (K : Char2Field) (x y z : K.carrier) :
    K.mul (K.add x y) z = K.add (K.mul x z) (K.mul y z) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm z, K.mul_comm z]

theorem K_add_cancel (K : Char2Field) (x y : K.carrier) (h : K.add x y = x) : y = K.zero := by
  have := congrArg (K.add x) h
  rw [← K.add_assoc, K.add_self, K.zero_add] at this
  exact this

theorem K_mul_zero (K : Char2Field) (x : K.carrier) : K.mul x K.zero = K.zero := by
  apply K_add_cancel K (K.mul x K.zero)
  rw [← K.left_distrib, K.zero_add]

open Classical in
noncomputable def kInv (K : Char2Field) (x : K.carrier) : K.carrier :=
  if x = K.zero then K.zero else K.inv x

noncomputable abbrev KF (K : Char2Field) : Field K.carrier :=
  letI i1 : Add K.carrier := ⟨K.add⟩
  letI i2 : Zero K.carrier := ⟨K.zero⟩
  letI i3 : Neg K.carrier := ⟨id⟩
  letI i4 : Sub K.carrier := ⟨K.add⟩
  { add := K.add
    zero := K.zero
    mul := K.mul
    one := K.one
    neg := id
    sub := K.add
    inv := kInv K
    add_assoc := K.add_assoc
    zero_add := K.zero_add
    add_zero := K_add_zero K
    add_comm := K.add_comm
    mul_assoc := K.mul_assoc
    one_mul := K.one_mul
    mul_one := fun x => by
      change K.mul x K.one = x
      rw [K.mul_comm]; exact K.one_mul x
    zero_mul := fun x => by
      change K.mul K.zero x = K.zero
      rw [K.mul_comm]; exact K_mul_zero K x
    mul_zero := K_mul_zero K
    left_distrib := K.left_distrib
    right_distrib := K_right_distrib K
    mul_comm := K.mul_comm
    neg_add_cancel := K.add_self
    sub_eq_add_neg := fun _ _ => rfl
    nsmul := nsmulRec
    zsmul := zsmulRec
    exists_pair_ne := ⟨K.zero, K.one, K.zero_ne_one⟩
    mul_inv_cancel := fun x hx => by
      change K.mul x (kInv K x) = K.one
      unfold kInv; rw [if_neg (show ¬ x = K.zero from hx)]; exact K.mul_inv_cancel x hx
    inv_zero := by
      change kInv K K.zero = K.zero
      unfold kInv; simp
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

theorem fieldSum_eq (K : Char2Field) {α : Type} (l : List α) (f : α → K.carrier) :
    fieldSum K l f = @List.sum _ (KF K).toAdd (KF K).toZero (l.map f) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [fieldSum, List.map_cons, List.sum_cons, ih]; rfl

theorem sum_qElems (K : Char2Field) (n : Nat) (f : QElem n → K.carrier) :
    fieldSum K (qElems n) f = @Finset.sum _ _ (KF K).toAddCommMonoid Finset.univ f := by
  let _ := KF K
  rw [fieldSum_eq]
  change ((qElems n).map f).sum = _
  rw [qElems, List.map_append, List.sum_append, List.map_map, List.map_map]
  rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
  rw [← (qEquiv n).symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_add_distrib.symm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp [qEquiv, add_comm]


theorem m_eq (n : Nat) (hn : 2 ≤ n) : qHalfOrder n = 2 * qQuarterOrder n := by
  unfold qHalfOrder qQuarterOrder
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp [pow_succ]; ring

theorem h_ge (n : Nat) (hn : 3 ≤ n) : 2 ≤ qQuarterOrder n := by
  unfold qQuarterOrder
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simp only [show k + 3 - 2 = k + 1 by omega, pow_succ]
  have := Nat.one_le_two_pow (n := k); omega

theorem dbl_zero (n : Nat) (hn : 3 ≤ n) (i : Nat) (hi : i < qHalfOrder n) :
    ((i : ZMod (qHalfOrder n)) + i = 0) ↔ (i = 0 ∨ i = qQuarterOrder n) := by
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff, m_eq n (by omega)]
  rw [m_eq n (by omega)] at hi
  constructor
  · rintro ⟨k, hk⟩
    have : k < 2 := by
      by_contra hc
      have : 2 * qQuarterOrder n * 2 ≤ 2 * qQuarterOrder n * k := Nat.mul_le_mul_left _ (by omega)
      omega
    interval_cases k
    · left; omega
    · right; omega
  · rintro (rfl | rfl)
    · simp
    · exact ⟨1, by ring⟩

theorem h_ne_zero (n : Nat) (hn : 3 ≤ n) : (qQuarterOrder n : ZMod (qHalfOrder n)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, m_eq n (by omega)]
  have := h_ge n hn
  intro ⟨k, hk⟩
  rcases k with _ | k
  · omega
  · have : 2 * qQuarterOrder n * (k + 1) ≥ 2 * qQuarterOrder n := Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem two_ne_zero' (n : Nat) (hn : 3 ≤ n) : ((1 : ZMod (qHalfOrder n)) + 1) ≠ 0 := by
  intro h
  have h2 := h_ge n hn
  have := (dbl_zero n hn 1 (by rw [m_eq n (by omega)]; omega)).mp (by push_cast; exact h)
  omega

theorem castlt {m : Nat} (i j : Nat) (hi : i < m) (hj : j < m) :
    (i : ZMod m) = (j : ZMod m) ↔ i = j := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

theorem zv_genA (n : Nat) : zv (qGenA n) = 1 := by
  simp [zv, qGenA]

theorem zv_powA (n k : Nat) : zv (qPow (qGenA n) k) = k ∧ (qPow (qGenA n) k).hasB = false := by
  induction k with
  | zero => exact ⟨by simp [qPow, zv_one], rfl⟩
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · simp only [qPow]; rw [zv_mul]
      have hb : (qGenA n).hasB = false := rfl
      simp only [hb, ih.1, zv_genA]; push_cast; ring
    · simp only [qPow]; rw [hasB_mul, ih.2]; rfl

theorem zv_genB (n : Nat) : zv (qGenB n) = 0 := by simp [zv, qGenB]
theorem zv_Z (n : Nat) : zv (qCentralZ n) = qQuarterOrder n := by simp [zv, qCentralZ]

theorem part1 (n : Nat) (hn : 3 ≤ n) :
      ((∀ x y z : QElem n, qMul (qMul x y) z = qMul x (qMul y z)) ∧
       (∀ x : QElem n, qMul (qOne n) x = x ∧ qMul x (qOne n) = x) ∧
       (∀ x : QElem n, qMul (qInv x) x = qOne n ∧ qMul x (qInv x) = qOne n) ∧
       qPow (qGenA n) (qHalfOrder n) = qOne n ∧
       qMul (qGenB n) (qGenB n) = qCentralZ n ∧
       qCentralZ n = qPow (qGenA n) (qQuarterOrder n) ∧
       qMul (qMul (qGenB n) (qGenA n)) (qInv (qGenB n)) = qInv (qGenA n) ∧
       (∀ g : QElem n, (qMul g g = qOne n ∧ g ≠ qOne n) ↔ g = qCentralZ n) ∧
       (∀ g : QElem n, (∀ x : QElem n, qMul g x = qMul x g) ↔ (g = qOne n ∨ g = qCentralZ n))) := by
  have t := two_h n
  have hA : (qGenA n).hasB = false := rfl
  have hB : (qGenB n).hasB = true := rfl
  have hZ : (qCentralZ n).hasB = false := rfl
  refine ⟨q_assoc, fun x => ⟨q_one_mul x, q_mul_one x⟩, fun x => ⟨q_inv_mul x, q_mul_inv x⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [qext, (zv_powA n _).1, (zv_powA n _).2, zv_one]; simp [hasB_one]
  · rw [qext, zv_mul, zv_Z, hB, zv_genB, hasB_mul, hB]; simp [hZ]
  · rw [qext, (zv_powA n _).1, (zv_powA n _).2, zv_Z]; simp [hZ]
  · rw [qext, zv_mul, zv_mul, zv_inv, zv_inv, hasB_mul, hasB_inv, hasB_inv, hasB_mul, hA, hB,
      zv_genA, zv_genB]
    simp
    exact rfl
  · intro g
    rcases g with ⟨⟨i, hi⟩, bg⟩
    rw [qext (qMul _ _) (qOne n), Ne, qext _ (qOne n), qext _ (qCentralZ n)]
    cases bg
    · simp [zv_mul, hasB_mul, zv_one, hasB_one, zv_Z, hZ, zv_mk]
      have hh := h_ge n hn
      have hm := m_eq n (by omega)
      have e0 := castlt (m := qHalfOrder n) i 0 hi (by omega)
      rw [Nat.cast_zero] at e0
      rw [dbl_zero n hn i hi, e0, castlt i _ hi (by omega)]
      omega
    · simp [zv_mul, hasB_mul, zv_one, hasB_one, zv_Z, hZ, zv_mk]
      exact h_ne_zero n hn
  · intro g
    constructor
    · intro hc
      rcases g with ⟨⟨i, hi⟩, bg⟩
      cases bg
      · have h1 := hc (qGenB n)
        rw [qext] at h1
        simp [zv_mul, hasB_mul, zv_genB, hB, zv_mk] at h1
        have hh := h_ge n hn
        have hm := m_eq n (by omega)
        have h2 : (i : ZMod (qHalfOrder n)) + i = 0 := by linear_combination h1
        rw [dbl_zero n hn i hi] at h2
        rw [qext, qext, zv_one, zv_Z, zv_mk]
        rcases h2 with rfl | rfl
        · left; simp [hasB_one]
        · right; simp [hZ]
      · have h1 := hc (qGenA n)
        rw [qext] at h1
        simp [zv_mul, hasB_mul, zv_genA, hA, zv_mk] at h1
        exact absurd (by linear_combination -h1) (two_ne_zero' n hn)
    · rintro (rfl | rfl) x
      · rw [q_one_mul, q_mul_one]
      · rw [qext]
        rcases x with ⟨⟨i, hi⟩, bx⟩
        cases bx <;> simp [zv_mul, hasB_mul, zv_Z, hZ, zv_mk] <;>
          first | ring1 | linear_combination t | linear_combination -t


noncomputable instance KFinst (K : Char2Field) : Field K.carrier := KF K

theorem algMul_eq (K : Char2Field) {n : Nat} (r s : QAlg K n) (g : QElem n) :
    algMul K r s g = ∑ x, r x * s (x⁻¹ * g) := by
  unfold algMul; rw [sum_qElems]; rfl

theorem algBasis_eq (K : Char2Field) {n : Nat} (g x : QElem n) :
    algBasis K g x = if x = g then 1 else 0 := by
  unfold algBasis
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    rcases x with ⟨i, bx⟩; rcases g with ⟨j, bg⟩
    simp only at h1 h2; subst h2; rw [Fin.ext h1]
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem algAdd_eq (K : Char2Field) {n : Nat} (r s : QAlg K n) : algAdd K r s = r + s := rfl
theorem algSmul_eq (K : Char2Field) {n : Nat} (c : K.carrier) (r : QAlg K n) :
    algSmul K c r = c • r := rfl
theorem algZero_eq (K : Char2Field) (n : Nat) : algZero K n = 0 := rfl

theorem algAug_eq (K : Char2Field) {n : Nat} (r : QAlg K n) : algAug K r = ∑ x, r x := by
  unfold algAug; rw [sum_qElems]

theorem alg_assoc (K : Char2Field) {n : Nat} (r s t : QAlg K n) :
    algMul K (algMul K r s) t = algMul K r (algMul K s t) := by
  funext g
  simp only [algMul_eq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp (Equiv.mulLeft x)]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Equiv.coe_mulLeft, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem alg_one_mul (K : Char2Field) {n : Nat} (r : QAlg K n) : algMul K (algOne K n) r = r := by
  funext g
  rw [algMul_eq, algOne, Finset.sum_eq_single (1 : QElem n)]
  · rw [algBasis_eq, if_pos (one_def n)]; simp
  · intro b _ hb; rw [algBasis_eq, if_neg (by rw [← one_def]; exact hb)]; simp
  · simp

theorem alg_mul_one (K : Char2Field) {n : Nat} (r : QAlg K n) : algMul K r (algOne K n) = r := by
  funext g
  rw [algMul_eq, algOne, Finset.sum_eq_single g]
  · rw [algBasis_eq, if_pos (by rw [← one_def]; simp)]; simp
  · intro b _ hb; rw [algBasis_eq, if_neg]; · simp
    rw [← one_def]; intro h; apply hb
    have := congrArg (b * ·) h; simpa using this.symm
  · simp

theorem alg_left_distrib (K : Char2Field) {n : Nat} (r s t : QAlg K n) :
    algMul K r (algAdd K s t) = algAdd K (algMul K r s) (algMul K r t) := by
  funext g; simp only [algMul_eq, algAdd_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem alg_right_distrib (K : Char2Field) {n : Nat} (r s t : QAlg K n) :
    algMul K (algAdd K r s) t = algAdd K (algMul K r t) (algMul K s t) := by
  funext g; simp only [algMul_eq, algAdd_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem aug_mul (K : Char2Field) {n : Nat} (r s : QAlg K n) :
    algAug K (algMul K r s) = algAug K r * algAug K s := by
  simp only [algAug_eq, algMul_eq]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft x⁻¹) s

theorem aug_one (K : Char2Field) (n : Nat) : algAug K (algOne K n) = 1 := by
  rw [algAug_eq, algOne, Finset.sum_eq_single (qOne n)]
  · rw [algBasis_eq, if_pos rfl]
  · intro b _ hb; rw [algBasis_eq, if_neg hb]
  · simp

theorem trace_comm (K : Char2Field) {n : Nat} (r s : QAlg K n) :
    algTrace K (algMul K r s) = algTrace K (algMul K s r) := by
  simp only [algTrace, algMul_eq]
  rw [← Equiv.sum_comp (Equiv.inv (QElem n))]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Equiv.inv_apply, inv_inv, ← one_def, mul_one]
  rw [mul_comm]

theorem trace_nondeg (K : Char2Field) {n : Nat} (r : QAlg K n)
    (h : ∀ s : QAlg K n, algTrace K (algMul K r s) = 0) : r = algZero K n := by
  funext g
  have := h (algBasis K g⁻¹)
  simp only [algTrace, algMul_eq, algBasis_eq] at this
  rw [Finset.sum_eq_single g] at this
  · simp [← one_def] at this; exact this
  · intro b _ hb
    rw [if_neg]; · simp
    rw [← one_def]; intro e; apply hb
    have := congrArg (· * b⁻¹) e; simp at this; rw [← inv_inj, this]
  · simp


theorem kadd_self (K : Char2Field) (x : K.carrier) : x + x = 0 := K.add_self x

theorem basis_mul (K : Char2Field) {n : Nat} (g : QElem n) (r : QAlg K n) (x : QElem n) :
    algMul K (algBasis K g) r x = r (g⁻¹ * x) := by
  rw [algMul_eq, Finset.sum_eq_single g]
  · rw [algBasis_eq, if_pos rfl, one_mul]
  · intro b _ hb; rw [algBasis_eq, if_neg hb, zero_mul]
  · simp

theorem basis_mul_basis (K : Char2Field) {n : Nat} (g h : QElem n) :
    algMul K (algBasis K g) (algBasis K h) = algBasis K (g * h) := by
  funext x
  rw [basis_mul, algBasis_eq, algBasis_eq]
  congr 1
  apply propext
  constructor
  · intro e; rw [← e]; simp
  · intro e; rw [e]; simp

theorem socle (K : Char2Field) {n : Nat} (r : QAlg K n) :
    (∀ g : QElem n, algMul K (algBasis K g) r = r) ↔
      ∃ c : K.carrier, r = algSmul K c (algNormQ K n) := by
  constructor
  · intro h
    refine ⟨r 1, ?_⟩
    funext x
    have := congrFun (h x) x
    rw [basis_mul, inv_mul_cancel] at this
    simp only [algSmul, algNormQ]
    rw [← this]; exact (K.mul_comm _ _).trans (K.one_mul _) |>.symm
  · rintro ⟨c, rfl⟩ g
    funext x
    rw [basis_mul]; rfl

theorem aug_add (K : Char2Field) {n : Nat} (r s : QAlg K n) :
    algAug K (algAdd K r s) = algAug K r + algAug K s := by
  simp only [algAug_eq, algAdd_eq, Pi.add_apply, Finset.sum_add_distrib]

theorem algPow_add (K : Char2Field) {n : Nat} (r : QAlg K n) (a b : Nat) :
    algPow K r (a + b) = algMul K (algPow K r a) (algPow K r b) := by
  induction a with
  | zero => simp [algPow, alg_one_mul]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [algPow]; rw [ih, alg_assoc]

theorem qPow_eq {n : Nat} (x : QElem n) (k : Nat) : qPow x k = x ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [qPow]; rw [ih, pow_succ']; rfl

theorem sq_basis_add_one (K : Char2Field) {n : Nat} (g : QElem n) :
    algMul K (algAdd K (algBasis K g) (algOne K n)) (algAdd K (algBasis K g) (algOne K n))
      = algAdd K (algBasis K (g * g)) (algOne K n) := by
  rw [alg_left_distrib, alg_right_distrib, alg_right_distrib, basis_mul_basis, alg_one_mul,
    alg_mul_one, alg_one_mul]
  funext x
  simp only [algAdd_eq, Pi.add_apply]
  rw [add_assoc, ← add_assoc (algBasis K g x), kadd_self, zero_add]

theorem pow_two_pow (K : Char2Field) {n : Nat} (g : QElem n) (k : Nat) :
    algPow K (algAdd K (algBasis K g) (algOne K n)) (2 ^ k)
      = algAdd K (algBasis K (g ^ (2 ^ k))) (algOne K n) := by
  induction k with
  | zero => simp [algPow, alg_mul_one]
  | succ k ih =>
    rw [pow_succ, mul_two, algPow_add, ih, sq_basis_add_one, ← pow_add, ← mul_two, ← pow_succ]

theorem basis_one_add_one (K : Char2Field) (n : Nat) :
    algAdd K (algBasis K (1 : QElem n)) (algOne K n) = algZero K n := by
  funext x; simp only [algAdd_eq, Pi.add_apply, algOne, ← one_def]; exact kadd_self K _

theorem genA_pow_m (n : Nat) : (qGenA n) ^ (qHalfOrder n) = 1 := by
  have h : qPow (qGenA n) (qHalfOrder n) = qOne n := by
    rw [qext, (zv_powA n _).1, (zv_powA n _).2, zv_one]; simp [hasB_one]
  rw [← qPow_eq, h]; rfl

theorem genA_pow_h (n : Nat) : (qGenA n) ^ (qQuarterOrder n) = qCentralZ n := by
  rw [← qPow_eq, qext, (zv_powA n _).1, (zv_powA n _).2, zv_Z]; simp; rfl

theorem genB_sq (n : Nat) : (qGenB n) * (qGenB n) = qCentralZ n := by
  have hB : (qGenB n).hasB = true := rfl
  rw [mul_def, qext, zv_mul, zv_Z, zv_genB, hasB_mul, hB]; simp; rfl

theorem Z_sq (n : Nat) : qCentralZ n * qCentralZ n = 1 := by
  rw [mul_def, qext, zv_mul, zv_Z, hasB_mul, one_def, zv_one]
  simp [hasB_one]; exact two_h n

theorem part2_pows (K : Char2Field) (n : Nat) (hn : 3 ≤ n) :
    algPow K (algGenX K n) (qHalfOrder n) = algZero K n ∧
    algPow K (algGenY K n) 2 = algPow K (algGenX K n) (qQuarterOrder n) ∧
    algPow K (algGenY K n) 4 = algZero K n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [algGenX, qHalfOrder, pow_two_pow, ← qHalfOrder, genA_pow_m, basis_one_add_one]
  · rw [algGenX, algGenY, qQuarterOrder, pow_two_pow, ← qQuarterOrder, genA_pow_h,
      show 2 = 2 ^ 1 by rfl, pow_two_pow, pow_one, pow_two, genB_sq]
  · rw [algGenY, show 4 = 2 ^ 2 by rfl, pow_two_pow,
      show qGenB n ^ 2 ^ 2 = (qGenB n * qGenB n) * (qGenB n * qGenB n) by
        rw [← pow_two, ← pow_two, ← pow_mul]; rfl,
      genB_sq, Z_sq, basis_one_add_one]


abbrev MG {K : Char2Field} {n : Nat} (M : QMod K n) : AddCommGroup M.carrier :=
  letI i1 : Add M.carrier := ⟨M.add⟩
  letI i2 : Zero M.carrier := ⟨M.zero⟩
  letI i3 : Neg M.carrier := ⟨id⟩
  letI i4 : Sub M.carrier := ⟨M.add⟩
  { add := M.add
    zero := M.zero
    neg := id
    sub := M.add
    add_assoc := M.add_assoc
    zero_add := M.zero_add
    add_zero := fun u => by
      change M.add u M.zero = u
      rw [M.add_comm]; exact M.zero_add u
    add_comm := M.add_comm
    neg_add_cancel := M.add_self
    sub_eq_add_neg := fun _ _ => rfl
    nsmul := nsmulRec
    zsmul := zsmulRec }

instance MGinst {K : Char2Field} {n : Nat} (M : QMod K n) : AddCommGroup M.carrier := MG M

theorem m_add_self {K : Char2Field} {n : Nat} (M : QMod K n) (u : M.carrier) : u + u = 0 :=
  M.add_self u

theorem m_eq_of_add {K : Char2Field} {n : Nat} (M : QMod K n) (u v : M.carrier)
    (h : u + v = 0) : u = v := by
  have : u + v + v = v := by rw [h, zero_add]
  rwa [add_assoc, m_add_self, add_zero] at this

def T {K : Char2Field} {n : Nat} (M : QMod K n) (g : QElem n) (u : M.carrier) : M.carrier :=
  M.act g u + u

theorem act_mul' {K : Char2Field} {n : Nat} (M : QMod K n) (g h : QElem n) (u : M.carrier) :
    M.act (g * h) u = M.act g (M.act h u) := M.act_mul g h u

theorem act_add' {K : Char2Field} {n : Nat} (M : QMod K n) (g : QElem n) (u v : M.carrier) :
    M.act g (u + v) = M.act g u + M.act g v := M.act_add g u v

theorem act_one' {K : Char2Field} {n : Nat} (M : QMod K n) (u : M.carrier) :
    M.act 1 u = u := M.act_one u

theorem TT {K : Char2Field} {n : Nat} (M : QMod K n) (g : QElem n) (u : M.carrier) :
    T M g (T M g u) = T M (g * g) u := by
  unfold T
  rw [act_add', act_mul']
  rw [show M.act g (M.act g u) + M.act g u + (M.act g u + u)
      = M.act g (M.act g u) + (M.act g u + M.act g u) + u by abel, m_add_self, add_zero]

theorem T_iter {K : Char2Field} {n : Nat} (M : QMod K n) (g : QElem n) (k : Nat) (u : M.carrier) :
    (T M g)^[2 ^ k] u = T M (g ^ (2 ^ k)) u := by
  induction k generalizing g u with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Function.iterate_mul]
    change (T M g)^[2 ^ k] ((T M g)^[2 ^ k] u) = _
    rw [ih, ih, TT, ← pow_add, ← mul_two]


theorem exists_last {α : Type} (f : α → α) (z : α) (N : Nat) (u : α) (hu : u ≠ z)
    (hN : f^[N] u = z) : ∃ j, f^[j] u ≠ z ∧ f (f^[j] u) = z := by
  classical
  have hex : ∃ j, f^[j] u = z := ⟨N, hN⟩
  let j := Nat.find hex
  have hj : f^[j] u = z := Nat.find_spec hex
  have hj0 : j ≠ 0 := by intro h; rw [h] at hj; exact hu hj
  refine ⟨j - 1, Nat.find_min hex (by omega), ?_⟩
  rw [← Function.iterate_succ_apply' f (j - 1), show (j - 1).succ = j by omega]; exact hj

theorem genAB_rel (n : Nat) : qGenA n * qGenB n = qGenB n * (qGenA n)⁻¹ := by
  have t := two_h n
  rw [mul_def, mul_def, inv_def, qext, zv_mul, zv_mul, zv_inv, hasB_mul, hasB_mul, hasB_inv]
  have hA : (qGenA n).hasB = false := rfl
  have hB : (qGenB n).hasB = true := rfl
  simp [hA, hB, zv_genA, zv_genB]

theorem elem_decomp (n : Nat) (g : QElem n) :
    g = qGenA n ^ g.idx.val * (if g.hasB then qGenB n else 1) := by
  rw [qext]
  have hA := zv_powA n g.idx.val
  rw [← qPow_eq]
  cases hb : g.hasB
  · simp only [if_false, Bool.false_eq_true, mul_one]
    exact ⟨hA.1.symm, by rw [hA.2]⟩
  · simp only [if_true]
    rw [mul_def, zv_mul, hasB_mul, hA.1, hA.2, zv_genB]
    exact ⟨by simp [zv], rfl⟩

theorem act_pow_fixed {K : Char2Field} {n : Nat} (M : QMod K n) (g : QElem n) (w : M.carrier)
    (ha : M.act g w = w) (k : Nat) : M.act (g ^ k) w = w := by
  induction k with
  | zero => exact act_one' M w
  | succ k ih => rw [pow_succ, act_mul', ha, ih]

theorem fixed_all {K : Char2Field} {n : Nat} (M : QMod K n) (w : M.carrier)
    (ha : M.act (qGenA n) w = w) (hb : M.act (qGenB n) w = w) (g : QElem n) : M.act g w = w := by
  rw [elem_decomp n g, act_mul']
  have hp : ∀ k, M.act (qGenA n ^ k) w = w := by
    intro k; induction k with
    | zero => exact act_one' M w
    | succ k ih => rw [pow_succ, act_mul', ha, ih]
  cases g.hasB
  · simp only [if_false, Bool.false_eq_true]; rw [act_one', hp]
  · simp only [if_true]; rw [hb, hp]

theorem fixed_point {K : Char2Field} {n : Nat} (hn : 3 ≤ n) (M : QMod K n) (u : M.carrier)
    (hu : u ≠ M.zero) : ∃ v : M.carrier, v ≠ M.zero ∧ ∀ g : QElem n, M.act g v = v := by
  have hTa : (T M (qGenA n))^[2 ^ (n - 1)] u = 0 := by
    rw [T_iter, ← qHalfOrder, genA_pow_m]; unfold T; rw [act_one']; exact m_add_self M u
  obtain ⟨j, hj1, hj2⟩ := exists_last (T M (qGenA n)) 0 _ u hu hTa
  set v := (T M (qGenA n))^[j] u
  have hav : M.act (qGenA n) v = v := m_eq_of_add M _ _ hj2
  have hai : M.act (qGenA n)⁻¹ v = v := by
    conv_lhs => rw [← hav]
    rw [← act_mul', inv_mul_cancel, act_one']
  by_cases hw : T M (qGenB n) v = 0
  · exact ⟨v, hj1, fixed_all M v hav (m_eq_of_add M _ _ hw)⟩
  · refine ⟨T M (qGenB n) v, hw, fixed_all M _ ?_ ?_⟩
    · unfold T; rw [act_add', ← act_mul', genAB_rel, act_mul', hai, hav]
    · apply m_eq_of_add M
      change T M (qGenB n) (T M (qGenB n) v) = 0
      rw [TT, genB_sq, ← genA_pow_h]
      unfold T
      rw [act_pow_fixed M _ v hav]; exact m_add_self M v


theorem smul_zero' {K : Char2Field} {n : Nat} (M : QMod K n) (v : M.carrier) :
    M.smul K.zero v = M.zero := by
  have h := M.add_smul K.zero K.zero v
  rw [K.zero_add] at h
  have h2 : M.smul K.zero v + M.smul K.zero v + M.smul K.zero v = M.smul K.zero v :=
    by rw [m_add_self, zero_add]
  change M.smul K.zero v = M.add (M.smul K.zero v) (M.smul K.zero v) at h
  rw [show M.add (M.smul K.zero v) (M.smul K.zero v) = M.smul K.zero v + M.smul K.zero v from rfl,
    m_add_self] at h
  exact h

theorem part3 {K : Char2Field} {n : Nat} (hn : 3 ≤ n) :
    (∀ M : QMod K n, (∃ u : M.carrier, u ≠ M.zero) →
        ∃ v : M.carrier, v ≠ M.zero ∧ ∀ g : QElem n, M.act g v = v) ∧
    (∀ M : QMod K n, IsSimpleMod M →
        (∀ g : QElem n, ∀ u : M.carrier, M.act g u = u) ∧
        ∃ v : M.carrier, v ≠ M.zero ∧ ∀ u : M.carrier, ∃ c : K.carrier, u = M.smul c v) := by
  refine ⟨fun M ⟨u, hu⟩ => fixed_point hn M u hu, ?_⟩
  intro M ⟨⟨u, hu⟩, hS⟩
  obtain ⟨v, hv, hfix⟩ := fixed_point hn M u hu
  have hsub : IsSubmodule M (fun x => ∃ c, x = M.smul c v) := by
    refine ⟨⟨K.zero, (smul_zero' M v).symm⟩, ?_, ?_, ?_⟩
    · rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩; exact ⟨K.add c d, (M.add_smul c d v).symm⟩
    · rintro e _ ⟨c, rfl⟩; exact ⟨K.mul e c, (M.mul_smul e c v).symm⟩
    · rintro g _ ⟨c, rfl⟩; exact ⟨c, by rw [M.act_smul, hfix]⟩
  have hall : ∀ x, ∃ c, x = M.smul c v := by
    rcases hS _ hsub with h | h
    · exact absurd (h v ⟨K.one, (M.one_smul v).symm⟩) hv
    · exact h
  refine ⟨fun g x => ?_, v, hv, hall⟩
  obtain ⟨c, rfl⟩ := hall x
  rw [M.act_smul, hfix]


noncomputable def pk (K : Char2Field) (k : Nat) : K.carrier := if k % 2 = 0 then 0 else 1

theorem pk_add_of (K : Char2Field) (k i j : Nat) (h : k % 2 = (i + j) % 2) :
    pk K k = pk K i + pk K j := by
  unfold pk
  split_ifs <;> first | omega | simp | exact (kadd_self K 1).symm

noncomputable def cpar (K : Char2Field) {n : Nat} (lam : K.carrier) (g : QElem n) : K.carrier :=
  pk K g.idx.val + (if g.hasB then lam else 0)

theorem h_even (n : Nat) (hn : 3 ≤ n) : qQuarterOrder n % 2 = 0 := by
  have := m_eq (n - 1) (by omega)
  unfold qHalfOrder qQuarterOrder at *
  rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega] at this
  omega

theorem cpar_mul (K : Char2Field) {n : Nat} (hn3 : 3 ≤ n) (lam : K.carrier) (g h : QElem n) :
    cpar K lam (qMul g h) = cpar K lam g + cpar K lam h := by
  have hn : 2 ≤ n := by omega
  have hm := m_eq n hn
  have he := h_even n hn3
  have hmod : ∀ k, k % qHalfOrder n % 2 = k % 2 := fun k =>
    Nat.mod_mod_of_dvd _ ⟨qQuarterOrder n, hm⟩
  rcases g with ⟨⟨i, hi⟩, bg⟩; rcases h with ⟨⟨j, hj⟩, bh⟩
  have hl := kadd_self K lam
  cases bg <;> cases bh <;> simp only [qMul, cpar, if_true, if_false, Bool.false_eq_true]
  · rw [pk_add_of K _ i j (by rw [hmod])]; simp
  · rw [pk_add_of K _ i j (by rw [hmod])]; simp; ring
  · rw [pk_add_of K _ i j (by rw [hmod]; omega)]; simp; ring
  · rw [pk_add_of K _ i j (by rw [hmod]; omega)]; simp
    first | linear_combination hl | linear_combination -hl

noncomputable def Mlam (K : Char2Field) (n : Nat) (hn : 3 ≤ n) (lam : K.carrier) : QMod K n where
  carrier := K.carrier × K.carrier
  zero := 0
  add := (· + ·)
  smul c u := c • u
  act g u := (u.1 + cpar K lam g * u.2, u.2)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_self u := by ext <;> exact kadd_self K _
  smul_add c u v := smul_add c u v
  add_smul c d u := add_smul c d u
  mul_smul c d u := mul_smul c d u
  one_smul u := one_smul _ u
  act_one u := by
    have : cpar K lam (qOne n) = 0 := by simp [cpar, qOne, pk]
    simp [this]
  act_mul g h u := by
    simp only [cpar_mul K hn]; ext <;> simp; ring
  act_add g u v := by ext <;> simp; ring
  act_smul g c u := by ext <;> simp; ring


theorem cpar_a (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (lam : K.carrier) :
    cpar K lam (qGenA n) = 1 := by
  have hm := m_eq n (by omega)
  have hh := h_ge n hn
  have : 1 % qHalfOrder n = 1 := Nat.mod_eq_of_lt (by omega)
  simp [cpar, qGenA, pk, this]

theorem cpar_b (K : Char2Field) {n : Nat} (lam : K.carrier) : cpar K lam (qGenB n) = lam := by
  simp [cpar, qGenB, pk]

theorem Mlam_act (K : Char2Field) (n : Nat) (hn : 3 ≤ n) (lam : K.carrier) (g : QElem n)
    (u : K.carrier × K.carrier) :
    (Mlam K n hn lam).act g u = (u.1 + cpar K lam g * u.2, u.2) := rfl

theorem Mlam_full (K : Char2Field) (n : Nat) (hn : 3 ≤ n) (lam : K.carrier)
    (S : (Mlam K n hn lam).carrier → Prop) (hS : IsSubmodule (Mlam K n hn lam) S)
    (s : K.carrier × K.carrier) (hs : S s) (h2 : s.2 ≠ 0) : ∀ x, S x := by
  obtain ⟨h0, hadd, hsm, hact⟩ := hS
  have e1 : S ((1 : K.carrier), (0 : K.carrier)) := by
    have := hadd _ _ (hact (qGenA n) s hs) hs
    have := hsm (s.2)⁻¹ _ this
    have key : (s.2)⁻¹ • ((s.1 + cpar K lam (qGenA n) * s.2, s.2) + s)
        = ((1 : K.carrier), (0 : K.carrier)) := by
      rw [cpar_a K hn]
      ext
      · simp
        have hk := kadd_self K ((s.2)⁻¹ * s.1)
        have hi := inv_mul_cancel₀ h2
        linear_combination hk + hi
      · simp [kadd_self]
    exact key ▸ this
  have e2 : S ((0 : K.carrier), (1 : K.carrier)) := by
    have := hadd _ _ hs (hsm s.1 _ e1)
    have := hsm (s.2)⁻¹ _ this
    have key : (s.2)⁻¹ • (s + s.1 • ((1 : K.carrier), (0 : K.carrier)))
        = ((0 : K.carrier), (1 : K.carrier)) := by
      ext
      · simp [kadd_self]
      · simp [inv_mul_cancel₀ h2]
    exact key ▸ this
  intro x
  have := hadd _ _ (hsm x.1 _ e1) (hsm x.2 _ e2)
  have key : x.1 • ((1 : K.carrier), (0 : K.carrier)) + x.2 • ((0 : K.carrier), (1 : K.carrier))
      = x := by ext <;> simp
  exact key ▸ this

theorem Mlam_indec (K : Char2Field) (n : Nat) (hn : 3 ≤ n) (lam : K.carrier) :
    IsIndecomposableMod (Mlam K n hn lam) := by
  refine ⟨⟨((0 : K.carrier), (1 : K.carrier)), ?_⟩, ?_⟩
  · intro h
    have := congrArg Prod.snd h
    exact one_ne_zero this
  · intro U W hU hW hsum hdisj
    obtain ⟨u, w, hu, hw, he⟩ := hsum ((0 : K.carrier), (1 : K.carrier))
    have he2 : (1 : K.carrier) = u.2 + w.2 := congrArg Prod.snd he
    by_cases hu2 : u.2 = 0
    · left
      have hw2 : w.2 ≠ 0 := by rw [hu2, zero_add] at he2; rw [← he2]; exact one_ne_zero
      have := Mlam_full K n hn lam W hW w hw hw2
      intro x hx; exact hdisj x hx (this x)
    · right
      have := Mlam_full K n hn lam U hU u hu hu2
      intro x hx; exact hdisj x (this x) hx


theorem noniso_core (K : Char2Field) (n : Nat) (hn : 3 ≤ n) (lam mu : K.carrier)
    (f g : K.carrier × K.carrier → K.carrier × K.carrier) (hgf : ∀ u, g (f u) = u)
    (fadd : ∀ u v : K.carrier × K.carrier, f (u + v) = f u + f v)
    (fsm : ∀ (c : K.carrier) (u : K.carrier × K.carrier), f (c • u) = c • f u)
    (fact : ∀ (x : QElem n) (u : K.carrier × K.carrier),
      f (u.1 + cpar K lam x * u.2, u.2) = ((f u).1 + cpar K mu x * (f u).2, (f u).2)) :
    lam = mu := by
  have f0 : f 0 = 0 := by
    have := fadd 0 0
    rw [add_zero] at this
    have h2 : f 0 + f 0 = 0 := by ext <;> exact kadd_self K _
    rw [← this] at h2; exact h2
  set e2 : K.carrier × K.carrier := (0, 1)
  set p := (f e2).1
  set q := (f e2).2
  have ha := fact (qGenA n) e2
  have hb := fact (qGenB n) e2
  simp only [cpar_a K hn] at ha
  rw [cpar_b K, cpar_b K] at hb
  have e1 : f ((1 : K.carrier), (0 : K.carrier)) = (q, 0) := by
    have h1 := fadd ((0 + 1 * 1 : K.carrier), (1 : K.carrier)) e2
    rw [ha] at h1
    have : (((0 + 1 * 1 : K.carrier), (1 : K.carrier)) + e2) = ((1 : K.carrier), (0 : K.carrier)) := by
      ext
      · simp [e2]
      · simp [e2, kadd_self]
    rw [this] at h1
    rw [h1]
    ext
    · simp only [Prod.fst_add, one_mul]
      linear_combination kadd_self K p
    · simp only [Prod.snd_add]; exact kadd_self K q
  have elam : f ((lam : K.carrier), (0 : K.carrier)) = (lam * q, 0) := by
    have := fsm lam ((1 : K.carrier), (0 : K.carrier))
    rw [show lam • ((1 : K.carrier), (0 : K.carrier)) = ((lam : K.carrier), (0 : K.carrier)) by
      ext <;> simp] at this
    rw [this, e1]; ext <;> simp
  have emu : f ((lam : K.carrier), (0 : K.carrier)) = (mu * q, 0) := by
    have h1 := fadd ((0 + lam * 1 : K.carrier), (1 : K.carrier)) e2
    rw [hb] at h1
    have : (((0 + lam * 1 : K.carrier), (1 : K.carrier)) + e2) = ((lam : K.carrier), (0 : K.carrier)) := by
      ext
      · simp [e2]
      · simp [e2, kadd_self]
    rw [this] at h1
    rw [h1]
    ext
    · simp only [Prod.fst_add]
      linear_combination kadd_self K p
    · simp only [Prod.snd_add]; exact kadd_self K q
  have hq : q ≠ 0 := by
    intro hq0
    have : f ((1 : K.carrier), (0 : K.carrier)) = f 0 := by rw [e1, f0, hq0]; rfl
    have := congrArg g this
    rw [hgf, hgf] at this
    exact one_ne_zero (congrArg Prod.fst this)
  have := congrArg Prod.fst (elam.symm.trans emu)
  simp only at this
  exact mul_right_cancel₀ hq this

theorem Mlam_noniso (K : Char2Field) (n : Nat) (hn : 3 ≤ n) (lam mu : K.carrier)
    (h : ModIso (Mlam K n hn lam) (Mlam K n hn mu)) : lam = mu := by
  obtain ⟨f, g, hgf, _, hadd, hsm, hact⟩ := h
  exact noniso_core K n hn lam mu f g hgf hadd hsm hact

theorem part5 (K : Char2Field) (n : Nat) (hn : 3 ≤ n) :
    ∃ M : K.carrier → QMod K n,
      (∀ lam : K.carrier, (M lam).carrier = (K.carrier × K.carrier)) ∧
      (∀ lam : K.carrier, IsIndecomposableMod (M lam)) ∧
      (∀ lam mu : K.carrier, ModIso (M lam) (M mu) → lam = mu) :=
  ⟨Mlam K n hn, fun _ => rfl, Mlam_indec K n hn, Mlam_noniso K n hn⟩


theorem mul_basis (K : Char2Field) {n : Nat} (r : QAlg K n) (g x : QElem n) :
    algMul K r (algBasis K g) x = r (x * g⁻¹) := by
  rw [algMul_eq, Finset.sum_eq_single (x * g⁻¹)]
  · rw [algBasis_eq, if_pos (by group)]; simp
  · intro y _ hy; rw [algBasis_eq, if_neg]; · simp
    intro e; apply hy; rw [← e]; group
  · simp

theorem smul_algMul (K : Char2Field) {n : Nat} (c : K.carrier) (r s : QAlg K n) :
    algMul K (c • r) s = c • algMul K r s := by
  funext g
  simp only [algMul_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem algMul_smul (K : Char2Field) {n : Nat} (c : K.carrier) (r s : QAlg K n) :
    algMul K r (c • s) = c • algMul K r s := by
  funext g
  simp only [algMul_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem algMul_zero (K : Char2Field) {n : Nat} (r : QAlg K n) : algMul K r 0 = 0 := by
  funext g; simp [algMul_eq]

theorem zero_algMul (K : Char2Field) {n : Nat} (r : QAlg K n) : algMul K 0 r = 0 := by
  funext g; simp [algMul_eq]

theorem qadd_self (K : Char2Field) {n : Nat} (x : QAlg K n) : x + x = 0 := by
  funext g; exact kadd_self K (x g)

theorem mul_add' (K : Char2Field) {n : Nat} (r s t : QAlg K n) :
    algMul K r (s + t) = algMul K r s + algMul K r t := alg_left_distrib K r s t

theorem add_mul' (K : Char2Field) {n : Nat} (r s t : QAlg K n) :
    algMul K (r + s) t = algMul K r t + algMul K s t := alg_right_distrib K r s t

noncomputable def sh (K : Char2Field) {n : Nat} (g : QElem n) : QAlg K n →ₗ[K.carrier] QAlg K n :=
  LinearMap.funLeft K.carrier K.carrier (fun x => g⁻¹ * x)

theorem sh_apply (K : Char2Field) {n : Nat} (g : QElem n) (v : QAlg K n) (x : QElem n) :
    sh K g v x = v (g⁻¹ * x) := rfl

noncomputable def Tl (K : Char2Field) {n : Nat} (g : QElem n) : QAlg K n →ₗ[K.carrier] QAlg K n :=
  sh K g + LinearMap.id

theorem Tl_apply (K : Char2Field) {n : Nat} (g : QElem n) (v : QAlg K n) (x : QElem n) :
    Tl K g v x = v (g⁻¹ * x) + v x := rfl

theorem Tl_mul (K : Char2Field) {n : Nat} (g h : QElem n) (v : QAlg K n) :
    Tl K (g * h) v = sh K g (Tl K h v) + Tl K g v := by
  funext x
  simp only [Pi.add_apply, Tl_apply, sh_apply, mul_inv_rev, mul_assoc]
  linear_combination (-1 : K.carrier) * kadd_self K (v (g⁻¹ * x))

theorem Tl_one (K : Char2Field) {n : Nat} (v : QAlg K n) : Tl K 1 v = 0 := by
  funext x; simp only [Tl_apply, inv_one, one_mul]; exact kadd_self K _

theorem Tl_sq (K : Char2Field) {n : Nat} (g : QElem n) (v : QAlg K n) :
    Tl K g (Tl K g v) = Tl K (g * g) v := by
  funext x
  simp only [Tl_apply, mul_inv_rev, mul_assoc]
  linear_combination kadd_self K (v (g⁻¹ * x))

theorem Tl_iter (K : Char2Field) {n : Nat} (g : QElem n) (k : Nat) (u : QAlg K n) :
    (Tl K g)^[2 ^ k] u = Tl K (g ^ (2 ^ k)) u := by
  induction k generalizing g u with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Function.iterate_mul]
    change (Tl K g)^[2 ^ k] ((Tl K g)^[2 ^ k] u) = _
    rw [ih, ih, Tl_sq, ← pow_add, ← mul_two]

theorem gen_closure {n : Nat} (P : QElem n → Prop) (h1 : P 1) (ha : P (qGenA n))
    (hb : P (qGenB n)) (hmul : ∀ g h, P g → P h → P (g * h)) : ∀ g, P g := by
  have hp : ∀ k, P (qGenA n ^ k) := by
    intro k; induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ]; exact hmul _ _ ih ha
  intro g
  rw [elem_decomp n g]
  cases g.hasB
  · simp only [if_false, Bool.false_eq_true]; exact hmul _ _ (hp _) h1
  · simp only [if_true]; exact hmul _ _ (hp _) hb

theorem exists_last_mem {α : Type} (f : α → α) (S : α → Prop) (N : Nat) (u : α) (hu : ¬ S u)
    (hN : S (f^[N] u)) : ∃ j, ¬ S (f^[j] u) ∧ S (f (f^[j] u)) := by
  classical
  have hex : ∃ j, S (f^[j] u) := ⟨N, hN⟩
  let j := Nat.find hex
  have hj : S (f^[j] u) := Nat.find_spec hex
  have hj0 : j ≠ 0 := by intro h; rw [h] at hj; exact hu hj
  refine ⟨j - 1, Nat.find_min hex (by omega), ?_⟩
  rw [← Function.iterate_succ_apply' f (j - 1), show (j - 1).succ = j by omega]; exact hj

theorem invAB (n : Nat) : (qGenB n)⁻¹ * (qGenA n)⁻¹ = qGenA n * (qGenB n)⁻¹ := by
  have h := genAB_rel n
  have : (qGenA n * qGenB n)⁻¹ = (qGenB n * (qGenA n)⁻¹)⁻¹ := by rw [h]
  simpa using this

theorem genA_inv_pow (n : Nat) : (qGenA n)⁻¹ = qGenA n ^ (qHalfOrder n - 1) := by
  have hm : 1 ≤ qHalfOrder n := Nat.one_le_two_pow
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ', show qHalfOrder n - 1 + 1 = qHalfOrder n by omega, genA_pow_m]

theorem fixmod {K : Char2Field} {n : Nat} (S : Submodule K.carrier (QAlg K n))
    (hS : ∀ g v, v ∈ S → sh K g v ∈ S) (u : QAlg K n) (hu : u ∉ S) :
    ∃ v, v ∉ S ∧ ∀ g, Tl K g v ∈ S := by
  have clos : ∀ v : QAlg K n, Tl K (qGenA n) v ∈ S → Tl K (qGenB n) v ∈ S → ∀ g, Tl K g v ∈ S := by
    intro v ha hb
    apply gen_closure (fun g => Tl K g v ∈ S)
    · simp [Tl_one]
    · exact ha
    · exact hb
    · intro g h hg hh; rw [Tl_mul]; exact S.add_mem (hS _ _ hh) hg
  have powc : ∀ v : QAlg K n, Tl K (qGenA n) v ∈ S → ∀ k, Tl K (qGenA n ^ k) v ∈ S := by
    intro v ha k; induction k with
    | zero => simp [Tl_one]
    | succ k ih => rw [pow_succ, Tl_mul]; exact S.add_mem (hS _ _ ha) ih
  have hTa : (Tl K (qGenA n))^[2 ^ (n - 1)] u ∈ S := by
    rw [Tl_iter, ← qHalfOrder, genA_pow_m, Tl_one]; exact S.zero_mem
  obtain ⟨j, hj1, hj2⟩ := exists_last_mem (Tl K (qGenA n)) (· ∈ S) _ u hu hTa
  set v := (Tl K (qGenA n))^[j] u
  by_cases hw : Tl K (qGenB n) v ∈ S
  · exact ⟨v, hj1, clos v hj2 hw⟩
  · refine ⟨Tl K (qGenB n) v, hw, clos _ ?_ ?_⟩
    · have hinv : Tl K (qGenA n)⁻¹ v ∈ S := by rw [genA_inv_pow]; exact powc v hj2 _
      have e : Tl K (qGenA n) (Tl K (qGenB n) v)
          = sh K (qGenB n) (Tl K (qGenA n)⁻¹ v) + Tl K (qGenA n) v := by
        funext x
        simp only [Pi.add_apply, Tl_apply, sh_apply, inv_inv]
        rw [← mul_assoc, invAB, mul_assoc]
        ring
      rw [e]; exact S.add_mem (hS _ _ hinv) hj2
    · rw [Tl_sq, genB_sq, ← genA_pow_h]; exact powc v hj2 _

noncomputable def Sf (K : Char2Field) (n : Nat) : Nat → Submodule K.carrier (QAlg K n)
  | 0 => ⊥
  | k + 1 => ⨅ g : QElem n, (Sf K n k).comap (Tl K g)

theorem mem_Sf_succ {K : Char2Field} {n k : Nat} (v : QAlg K n) :
    v ∈ Sf K n (k + 1) ↔ ∀ g, Tl K g v ∈ Sf K n k := by
  simp [Sf, Submodule.mem_iInf, Submodule.mem_comap]

theorem Sf_sh {K : Char2Field} {n : Nat} (k : Nat) (g : QElem n) (v : QAlg K n)
    (hv : v ∈ Sf K n k) : sh K g v ∈ Sf K n k := by
  cases k with
  | zero =>
    simp only [Sf, Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]
  | succ k =>
    rw [mem_Sf_succ] at hv ⊢
    intro h
    have e : Tl K h (sh K g v) = Tl K (h * g) v + Tl K g v := by
      funext x
      simp only [Pi.add_apply, Tl_apply, sh_apply, mul_inv_rev, mul_assoc]
      linear_combination (-1 : K.carrier) * kadd_self K (v x)
    rw [e]; exact Submodule.add_mem _ (hv _) (hv _)

theorem Sf_mono {K : Char2Field} {n : Nat} (k : Nat) : Sf K n k ≤ Sf K n (k + 1) := by
  induction k with
  | zero => simp [Sf]
  | succ k ih =>
    intro v hv
    rw [mem_Sf_succ] at hv ⊢
    intro g; exact ih (hv g)

theorem Sf_strict {K : Char2Field} {n : Nat} (k : Nat) (h : Sf K n k ≠ ⊤) :
    Sf K n k < Sf K n (k + 1) := by
  obtain ⟨u, hu⟩ : ∃ u, u ∉ Sf K n k := by
    by_contra hc; push Not at hc; exact h (eq_top_iff.mpr (fun x _ => hc x))
  obtain ⟨v, hv1, hv2⟩ := fixmod (Sf K n k) (fun g v hv => Sf_sh k g v hv) u hu
  exact lt_of_le_of_ne (Sf_mono k) (fun e => hv1 (e ▸ (mem_Sf_succ v).mpr hv2))

theorem Sf_rank {K : Char2Field} {n : Nat} (k : Nat) :
    Sf K n k = ⊤ ∨ k ≤ Module.finrank K.carrier (Sf K n k) := by
  induction k with
  | zero => right; simp
  | succ k ih =>
    by_cases ht : Sf K n k = ⊤
    · left; exact eq_top_iff.mpr (ht ▸ Sf_mono k)
    · by_cases ht' : Sf K n (k + 1) = ⊤
      · left; exact ht'
      · right
        have := Submodule.finrank_lt_finrank_of_lt (Sf_strict k ht)
        rcases ih with h | h
        · exact absurd h ht
        · omega

theorem finrank_alg (K : Char2Field) (n : Nat) (hn : 1 ≤ n) :
    Module.finrank K.carrier (QAlg K n) = 2 ^ n := by
  rw [Module.finrank_fintype_fun_eq_card, card_q n hn]

theorem Sf_top {K : Char2Field} {n : Nat} (hn : 1 ≤ n) : Sf K n (2 ^ n) = ⊤ := by
  rcases Sf_rank (K := K) (n := n) (2 ^ n) with h | h
  · exact h
  · apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_le (Sf K n (2 ^ n))
    rw [finrank_alg K n hn] at this ⊢
    omega

theorem algMul_aug0 (K : Char2Field) {n : Nat} (r v : QAlg K n) (hr : algAug K r = 0) :
    algMul K r v = ∑ x, r x • Tl K x v := by
  funext g
  rw [algMul_eq, Finset.sum_apply]
  simp only [Pi.smul_apply, Tl_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  rw [algAug_eq] at hr
  rw [hr, zero_mul, add_zero]

theorem pow_down (K : Char2Field) {n : Nat} (r : QAlg K n) (hr : algAug K r = 0) :
    ∀ j k (v : QAlg K n), v ∈ Sf K n (k + j) → algMul K (algPow K r j) v ∈ Sf K n k := by
  intro j
  induction j with
  | zero => intro k v hv; simpa [algPow, alg_one_mul] using hv
  | succ j ih =>
    intro k v hv
    simp only [algPow]
    rw [alg_assoc]
    have h1 := ih (k + 1) v (by rw [show k + 1 + j = k + (j + 1) by omega]; exact hv)
    rw [algMul_aug0 K r _ hr]
    exact Submodule.sum_mem _ (fun x _ => Submodule.smul_mem _ _ (((mem_Sf_succ _).mp h1) x))

theorem nilp (K : Char2Field) {n : Nat} (hn : 1 ≤ n) (r : QAlg K n) (hr : algAug K r = K.zero) :
    algPow K r (2 ^ n) = algZero K n := by
  have := pow_down K r hr (2 ^ n) 0 (algOne K n) (by rw [zero_add, Sf_top hn]; trivial)
  rw [alg_mul_one] at this
  rw [algZero_eq]; simpa [Sf] using this

theorem aug_smul (K : Char2Field) {n : Nat} (c : K.carrier) (r : QAlg K n) :
    algAug K (c • r) = c * algAug K r := by
  simp [algAug_eq, Finset.mul_sum]

theorem algPow_one (K : Char2Field) {n : Nat} (r : QAlg K n) : algPow K r 1 = r := by
  simp [algPow, alg_mul_one]

theorem geo_left (K : Char2Field) {n : Nat} (r : QAlg K n) (N : Nat) :
    algMul K (algOne K n + r) (∑ k ∈ Finset.range N, algPow K r k) = algOne K n + algPow K r N := by
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, algMul_zero, algPow]; rw [qadd_self]
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add', ih, add_mul', alg_one_mul]
    have : algMul K r (algPow K r N) = algPow K r (N + 1) := rfl
    rw [this, show algOne K n + algPow K r N + (algPow K r N + algPow K r (N + 1))
      = algOne K n + (algPow K r N + algPow K r N) + algPow K r (N + 1) by abel, qadd_self, add_zero]

theorem geo_right (K : Char2Field) {n : Nat} (r : QAlg K n) (N : Nat) :
    algMul K (∑ k ∈ Finset.range N, algPow K r k) (algOne K n + r) = algOne K n + algPow K r N := by
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_algMul, algPow]; rw [qadd_self]
  | succ N ih =>
    rw [Finset.sum_range_succ, add_mul', ih, mul_add', alg_mul_one]
    have : algMul K (algPow K r N) r = algPow K r (N + 1) := by
      rw [algPow_add, algPow_one]
    rw [this, show algOne K n + algPow K r N + (algPow K r N + algPow K r (N + 1))
      = algOne K n + (algPow K r N + algPow K r N) + algPow K r (N + 1) by abel, qadd_self, add_zero]

theorem aug_basis (K : Char2Field) {n : Nat} (g : QElem n) : algAug K (algBasis K g) = 1 := by
  rw [algAug_eq, Finset.sum_eq_single g]
  · rw [algBasis_eq, if_pos rfl]
  · intro b _ hb; rw [algBasis_eq, if_neg hb]
  · simp

theorem locality (K : Char2Field) {n : Nat} (hn : 1 ≤ n) (u : QAlg K n) :
    (∃ v : QAlg K n, algMul K u v = algOne K n ∧ algMul K v u = algOne K n) ↔
      algAug K u ≠ K.zero := by
  constructor
  · rintro ⟨v, h1, _⟩ h0
    have := aug_mul K u v
    rw [h1, aug_one, show algAug K u = 0 from h0, zero_mul] at this
    exact one_ne_zero this
  · intro hc
    change algAug K u ≠ 0 at hc
    set c := algAug K u
    set r : QAlg K n := algOne K n + c⁻¹ • u
    have hr : algAug K r = K.zero := by
      change algAug K (algAdd K (algOne K n) (c⁻¹ • u)) = 0
      rw [aug_add, aug_one, aug_smul, inv_mul_cancel₀ hc]; exact kadd_self K 1
    have hN := nilp K hn r hr
    have hu : u = c • (algOne K n + r) := by
      simp only [r]
      rw [← add_assoc, qadd_self, zero_add, smul_smul, mul_inv_cancel₀ hc, one_smul]
    refine ⟨c⁻¹ • ∑ k ∈ Finset.range (2 ^ n), algPow K r k, ?_, ?_⟩
    · rw [hu, smul_algMul, algMul_smul, geo_left, hN, algZero_eq, add_zero, smul_smul,
        mul_inv_cancel₀ hc, one_smul]
    · rw [hu, smul_algMul, algMul_smul, geo_right, hN, algZero_eq, add_zero, smul_smul,
        inv_mul_cancel₀ hc, one_smul]

theorem part2 (K : Char2Field) (n : Nat) (hn : 3 ≤ n) :
        ((∀ r s t : QAlg K n, algMul K (algMul K r s) t = algMul K r (algMul K s t)) ∧
         (∀ r : QAlg K n, algMul K (algOne K n) r = r ∧ algMul K r (algOne K n) = r) ∧
         (∀ r s t : QAlg K n,
           algMul K r (algAdd K s t) = algAdd K (algMul K r s) (algMul K r t) ∧
           algMul K (algAdd K r s) t = algAdd K (algMul K r t) (algMul K s t)) ∧
         (algAug K (algOne K n) = K.one ∧
          (∀ r s : QAlg K n, algAug K (algAdd K r s) = K.add (algAug K r) (algAug K s)) ∧
          (∀ r s : QAlg K n, algAug K (algMul K r s) = K.mul (algAug K r) (algAug K s))) ∧
         algPow K (algGenX K n) (qHalfOrder n) = algZero K n ∧
         algPow K (algGenY K n) 2 = algPow K (algGenX K n) (qQuarterOrder n) ∧
         algPow K (algGenY K n) 4 = algZero K n ∧
         (∀ r : QAlg K n, algAug K r = K.zero → algPow K r (2 ^ n) = algZero K n) ∧
         (∀ u : QAlg K n,
           (∃ v : QAlg K n, algMul K u v = algOne K n ∧ algMul K v u = algOne K n) ↔
             algAug K u ≠ K.zero) ∧
         (∀ r s : QAlg K n, algTrace K (algMul K r s) = algTrace K (algMul K s r)) ∧
         (∀ r : QAlg K n, (∀ s : QAlg K n, algTrace K (algMul K r s) = K.zero) → r = algZero K n) ∧
         (∀ r : QAlg K n,
           (∀ g : QElem n, algMul K (algBasis K g) r = r) ↔
             ∃ c : K.carrier, r = algSmul K c (algNormQ K n))) := by
  obtain ⟨p1, p2, p3⟩ := part2_pows K n hn
  exact ⟨alg_assoc K, fun r => ⟨alg_one_mul K r, alg_mul_one K r⟩,
    fun r s t => ⟨alg_left_distrib K r s t, alg_right_distrib K r s t⟩,
    ⟨aug_one K n, aug_add K, aug_mul K⟩, p1, p2, p3, nilp K (by omega),
    locality K (by omega), trace_comm K, trace_nondeg K, socle K⟩

theorem hasB_mul' {n : Nat} (x y : QElem n) : (x * y).hasB = xor x.hasB y.hasB := hasB_mul x y
theorem hasB_inv' {n : Nat} (x : QElem n) : x⁻¹.hasB = x.hasB := hasB_inv x
theorem hasB_A (n : Nat) : (qGenA n).hasB = false := rfl
theorem hasB_B (n : Nat) : (qGenB n).hasB = true := rfl
theorem hasB_1 (n : Nat) : (1 : QElem n).hasB = false := rfl

theorem eq_of_add' (K : Char2Field) {x y : K.carrier} (h : x + y = 0) : x = y := by
  linear_combination h - kadd_self K y

theorem mulB1 (K : Char2Field) {n : Nat} (u : QAlg K n) (k g : QElem n) :
    algMul K u (algBasis K k + algOne K n) g = u (g * k⁻¹) + u g := by
  rw [mul_add', Pi.add_apply, mul_basis, alg_mul_one]

theorem B1mul (K : Char2Field) {n : Nat} (u : QAlg K n) (k g : QElem n) :
    algMul K (algBasis K k + algOne K n) u g = u (k⁻¹ * g) + u g := by
  rw [add_mul', Pi.add_apply, basis_mul, alg_one_mul]

theorem T_apply (K : Char2Field) {n : Nat} (g : QElem n) :
    algHalfNormA K n g = if g.hasB = false ∧ g.idx.val < qQuarterOrder n then 1 else 0 := by
  unfold algHalfNormA; cases g.hasB <;> simp <;> rfl

theorem T_hasB (K : Char2Field) {n : Nat} (g : QElem n) (hg : g.hasB = true) :
    algHalfNormA K n g = 0 := by
  rw [T_apply, if_neg]; simp [hg]

theorem T_one (K : Char2Field) {n : Nat} : algHalfNormA K n 1 = 1 := by
  rw [T_apply, if_pos]
  exact ⟨rfl, Nat.two_pow_pos _⟩

theorem T_ainv (K : Char2Field) {n : Nat} (hn : 3 ≤ n) : algHalfNormA K n (qGenA n)⁻¹ = 0 := by
  have hm := m_eq n (by omega)
  have hh := h_ge n hn
  have e1 : 1 % qHalfOrder n = 1 := Nat.mod_eq_of_lt (by omega)
  have e2 : (qHalfOrder n - 1) % qHalfOrder n = qHalfOrder n - 1 := Nat.mod_eq_of_lt (by omega)
  rw [T_apply, if_neg]
  show ¬ ((qInv (qGenA n)).hasB = false ∧ (qInv (qGenA n)).idx.val < qQuarterOrder n)
  simp only [qInv, qGenA, e1, e2]
  omega

theorem pred_idx {n : Nat} (g k : QElem n) (hz : zv k = zv g - 1) :
    k.idx.val = if g.idx.val = 0 then qHalfOrder n - 1 else g.idx.val - 1 := by
  have hm : 1 ≤ qHalfOrder n := Nat.one_le_two_pow
  have hg := g.idx.isLt
  have hk := k.idx.isLt
  unfold zv at hz
  split_ifs with h0
  · rw [h0, Nat.cast_zero, zero_sub] at hz
    have : ((qHalfOrder n - 1 : Nat) : ZMod (qHalfOrder n)) = -1 := by
      rw [Nat.cast_sub hm, ZMod.natCast_self]; simp
    rw [← this] at hz
    exact (castlt _ _ hk (by omega)).mp hz
  · have : ((g.idx.val - 1 : Nat) : ZMod (qHalfOrder n)) = (g.idx.val : ZMod _) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [← this] at hz
    exact (castlt _ _ hk (by omega)).mp hz

theorem basis_apply_idx (K : Char2Field) {n : Nat} (g x : QElem n) :
    algBasis K g x = if x.idx.val = g.idx.val ∧ x.hasB = g.hasB then 1 else 0 := rfl

theorem TX_pt (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (g k : QElem n)
    (hgk : g.hasB = false → zv k = zv g - 1) (hb : k.hasB = g.hasB) :
    algHalfNormA K n k + algHalfNormA K n g
      = (algBasis K (qCentralZ n) + algOne K n) g := by
  have hm := m_eq n (by omega)
  have hh := h_ge n hn
  have hzi : (qCentralZ n).idx.val = qQuarterOrder n := Nat.mod_eq_of_lt (by omega)
  rw [Pi.add_apply, algOne, basis_apply_idx, basis_apply_idx, T_apply, T_apply, hzi, hb]
  have h1 : (qOne n).idx.val = 0 := rfl
  have h2 : (qCentralZ n).hasB = false := rfl
  have h3 : (qOne n).hasB = false := rfl
  rw [h1, h2, h3]
  cases hgb : g.hasB
  · rw [pred_idx g k (hgk hgb)]
    simp only [true_and, and_true]
    have hg := g.idx.isLt
    split_ifs <;> first | omega | (simp only [add_zero]; exact kadd_self K _) | simp
  · simp

theorem TX_eq (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    algMul K (algHalfNormA K n) (algBasis K (qGenA n) + algOne K n)
      = algBasis K (qCentralZ n) + algOne K n := by
  funext g
  rw [mulB1]
  apply TX_pt K hn
  · intro hg
    rw [mul_def, inv_def, zv_mul, zv_inv, hasB_A, hg]
    simp [zv_genA]; ring
  · rw [hasB_mul', hasB_inv', hasB_A]; simp

theorem XT_eq (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    algMul K (algBasis K (qGenA n) + algOne K n) (algHalfNormA K n)
      = algBasis K (qCentralZ n) + algOne K n := by
  funext g
  rw [B1mul]
  apply TX_pt K hn
  · intro _
    rw [mul_def, inv_def, zv_mul, zv_inv, hasB_inv, hasB_A]
    simp [zv_genA]; ring
  · rw [hasB_mul', hasB_inv', hasB_A]; simp

theorem bp (K : Char2Field) {n : Nat} (g h : QElem n) :
    algMul K (algBasis K g + algOne K n) (algBasis K h + algOne K n)
      = algBasis K (g * h) + algBasis K g + algBasis K h + algOne K n := by
  rw [mul_add', add_mul', add_mul', basis_mul_basis, alg_mul_one, alg_one_mul, alg_one_mul]
  abel

theorem aba (n : Nat) : qGenA n * qGenB n * qGenA n = qGenB n := by
  rw [genAB_rel]; group

theorem ZX_eq (K : Char2Field) {n : Nat} :
    algMul K (algBasis K (qGenA n * qGenB n) + algOne K n) (algBasis K (qGenA n) + algOne K n)
      = algMul K (algBasis K (qGenA n) + algOne K n) (algBasis K (qGenB n) + algOne K n) := by
  rw [bp, bp, aba]; abel

theorem ZZ_eq (K : Char2Field) {n : Nat} :
    algMul K (algBasis K (qGenA n * qGenB n) + algOne K n)
      (algBasis K (qGenA n * qGenB n) + algOne K n) = algBasis K (qCentralZ n) + algOne K n := by
  rw [bp, show qGenA n * qGenB n * (qGenA n * qGenB n) = qCentralZ n by
    rw [← mul_assoc, aba, genB_sq], add_assoc (algBasis K _), qadd_self, add_zero]

theorem YY_eq (K : Char2Field) {n : Nat} :
    algMul K (algBasis K (qGenB n) + algOne K n) (algBasis K (qGenB n) + algOne K n)
      = algBasis K (qCentralZ n) + algOne K n := by
  rw [bp, genB_sq, add_assoc (algBasis K _), qadd_self, add_zero]

theorem const_mul (K : Char2Field) {n : Nat} (c : K.carrier) (t : QAlg K n) :
    algMul K (fun _ => c) t = fun _ => c * algAug K t := by
  funext g
  rw [algMul_eq, algAug_eq, ← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv ((Equiv.inv (QElem n)).trans (Equiv.mulRight g)) _ _ (fun x => rfl)

theorem mulN (K : Char2Field) {n : Nat} (z : QAlg K n) :
    algMul K z (algNormQ K n) = fun _ => algAug K z := by
  funext g; rw [algMul_eq, algAug_eq]; simp only [algNormQ]
  exact Finset.sum_congr rfl (fun x _ => mul_one (z x))

theorem aug_X1 (K : Char2Field) {n : Nat} (g : QElem n) : algAug K (algBasis K g + algOne K n) = 0 := by
  rw [show algBasis K g + algOne K n = algAdd K (algBasis K g) (algOne K n) from rfl, aug_add,
    aug_basis, aug_one]; exact kadd_self K 1

theorem B1_N (K : Char2Field) {n : Nat} (g : QElem n) :
    algMul K (algBasis K g + algOne K n) (algNormQ K n) = 0 := by
  rw [mulN, aug_X1]; rfl

noncomputable def rmul (K : Char2Field) {n : Nat} (t : QAlg K n) : QAlg K n →ₗ[K.carrier] QAlg K n where
  toFun v := algMul K v t
  map_add' v w := add_mul' K v w t
  map_smul' c v := smul_algMul K c v t

noncomputable def augL (K : Char2Field) (n : Nat) : QAlg K n →ₗ[K.carrier] K.carrier where
  toFun := algAug K
  map_add' := aug_add K
  map_smul' := aug_smul K

noncomputable def d1L (K : Char2Field) (n : Nat) : (QAlg K n × QAlg K n) →ₗ[K.carrier] QAlg K n :=
  (rmul K (algBasis K (qGenA n) + algOne K n)).coprod (rmul K (algBasis K (qGenB n) + algOne K n))

noncomputable def d2L (K : Char2Field) (n : Nat) :
    (QAlg K n × QAlg K n) →ₗ[K.carrier] (QAlg K n × QAlg K n) :=
  ((rmul K (algHalfNormA K n)).coprod (rmul K (algBasis K (qGenA n * qGenB n) + algOne K n))).prod
    ((rmul K (algBasis K (qGenB n) + algOne K n)).coprod (rmul K (algBasis K (qGenA n) + algOne K n)))

noncomputable def d3L (K : Char2Field) (n : Nat) : QAlg K n →ₗ[K.carrier] (QAlg K n × QAlg K n) :=
  (rmul K (algBasis K (qGenA n) + algOne K n)).prod (rmul K (algBasis K (qGenA n * qGenB n) + algOne K n))

noncomputable def d4L (K : Char2Field) (n : Nat) : QAlg K n →ₗ[K.carrier] QAlg K n :=
  rmul K (algNormQ K n)

theorem d1_eq (K : Char2Field) (n : Nat) (p : QAlg K n × QAlg K n) : resD1 K n p = d1L K n p := rfl
theorem d2_eq (K : Char2Field) (n : Nat) (p : QAlg K n × QAlg K n) : resD2 K n p = d2L K n p := rfl
theorem d3_eq (K : Char2Field) (n : Nat) (p : QAlg K n) : resD3 K n p = d3L K n p := rfl
theorem d4_eq (K : Char2Field) (n : Nat) (p : QAlg K n) : resD4 K n p = d4L K n p := rfl

theorem d1_apply (K : Char2Field) (n : Nat) (p : QAlg K n × QAlg K n) :
    d1L K n p = algMul K p.1 (algBasis K (qGenA n) + algOne K n)
      + algMul K p.2 (algBasis K (qGenB n) + algOne K n) := rfl

theorem d2_apply (K : Char2Field) (n : Nat) (p : QAlg K n × QAlg K n) :
    d2L K n p = (algMul K p.1 (algHalfNormA K n)
        + algMul K p.2 (algBasis K (qGenA n * qGenB n) + algOne K n),
      algMul K p.1 (algBasis K (qGenB n) + algOne K n)
        + algMul K p.2 (algBasis K (qGenA n) + algOne K n)) := rfl

theorem d3_apply (K : Char2Field) (n : Nat) (w : QAlg K n) :
    d3L K n w = (algMul K w (algBasis K (qGenA n) + algOne K n),
      algMul K w (algBasis K (qGenA n * qGenB n) + algOne K n)) := rfl

theorem d4_apply (K : Char2Field) (n : Nat) (z : QAlg K n) :
    d4L K n z = algMul K z (algNormQ K n) := rfl

theorem d1d2 (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (q : QAlg K n × QAlg K n) :
    d1L K n (d2L K n q) = 0 := by
  rw [d1_apply, d2_apply]
  simp only
  rw [add_mul', add_mul', alg_assoc, alg_assoc, alg_assoc, alg_assoc, TX_eq K hn, YY_eq, ZX_eq,
    add_add_add_comm, qadd_self, qadd_self, add_zero]

theorem d2d3 (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (w : QAlg K n) :
    d2L K n (d3L K n w) = 0 := by
  rw [d2_apply, d3_apply]
  simp only
  rw [alg_assoc, alg_assoc, alg_assoc, alg_assoc, XT_eq K hn, ZZ_eq, ZX_eq, qadd_self, qadd_self]
  rfl

theorem d3d4 (K : Char2Field) {n : Nat} (z : QAlg K n) : d3L K n (d4L K n z) = 0 := by
  rw [d3_apply, d4_apply, mulN, const_mul, const_mul, aug_X1, aug_X1, mul_zero]
  rfl

theorem d4d1 (K : Char2Field) {n : Nat} (p : QAlg K n × QAlg K n) : d4L K n (d1L K n p) = 0 := by
  rw [d4_apply, d1_apply, add_mul', alg_assoc, alg_assoc, B1_N, B1_N]; simp only [algMul_zero, add_zero]

theorem range_d1_mul (K : Char2Field) {n : Nat} (s : QAlg K n) (r : QAlg K n)
    (hr : r ∈ LinearMap.range (d1L K n)) : algMul K s r ∈ LinearMap.range (d1L K n) := by
  obtain ⟨p, rfl⟩ := hr
  refine ⟨(algMul K s p.1, algMul K s p.2), ?_⟩
  rw [d1_apply, d1_apply]
  show algMul K (algMul K s p.1) _ + algMul K (algMul K s p.2) _ = _
  rw [mul_add' K s, alg_assoc, alg_assoc]

theorem ker_aug (K : Char2Field) {n : Nat} :
    LinearMap.ker (augL K n) = LinearMap.range (d1L K n) := by
  apply le_antisymm
  · intro r hr
    have hr' : algAug K r = 0 := hr
    have hcl : ∀ g : QElem n, algBasis K g + algOne K n ∈ LinearMap.range (d1L K n) := by
      apply gen_closure
      · rw [show algBasis K (1 : QElem n) = algOne K n from rfl, qadd_self]; exact Submodule.zero_mem _
      · refine ⟨(algOne K n, 0), ?_⟩
        rw [d1_apply]; simp only; rw [alg_one_mul, zero_algMul, add_zero]
      · refine ⟨(0, algOne K n), ?_⟩
        rw [d1_apply]; simp only; rw [alg_one_mul, zero_algMul, zero_add]
      · intro g h hg hh
        have e : algBasis K (g * h) + algOne K n
            = algMul K (algBasis K g) (algBasis K h + algOne K n) + (algBasis K g + algOne K n) := by
          rw [mul_add', basis_mul_basis, alg_mul_one, add_assoc, ← add_assoc (algBasis K g),
            qadd_self, zero_add]
        rw [e]; exact Submodule.add_mem _ (range_d1_mul K _ _ hh) hg
    have e : r = ∑ g, r g • (algBasis K g + algOne K n) := by
      funext x
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        ← Finset.sum_mul]
      rw [algAug_eq] at hr'
      rw [hr', zero_mul, add_zero, Finset.sum_eq_single x]
      · rw [algBasis_eq, if_pos rfl, mul_one]
      · intro b _ hb; rw [algBasis_eq, if_neg (Ne.symm hb), mul_zero]
      · simp
    rw [e]
    exact Submodule.sum_mem _ (fun g _ => Submodule.smul_mem _ _ (hcl g))
  · rintro _ ⟨p, rfl⟩
    show algAug K (d1L K n p) = 0
    rw [d1_apply, show ∀ a b : QAlg K n, a + b = algAdd K a b from fun _ _ => rfl, aug_add,
      aug_mul, aug_mul, aug_X1, aug_X1, mul_zero, mul_zero, add_zero]

theorem ker_d4 (K : Char2Field) {n : Nat} :
    LinearMap.ker (d4L K n) = LinearMap.range (d1L K n) := by
  rw [← ker_aug]
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker, d4_apply, mulN]
  constructor
  · intro h; exact congrFun h 1
  · intro h; funext g; exact h

theorem ker_d3 (K : Char2Field) {n : Nat} :
    LinearMap.ker (d3L K n) = LinearMap.range (d4L K n) := by
  apply le_antisymm
  · intro w hw
    rw [LinearMap.mem_ker, d3_apply] at hw
    have h1 : ∀ x, w (x * (qGenA n)⁻¹) + w x = 0 := by
      intro x; have := congrFun (congrArg Prod.fst hw) x
      simp only [Prod.fst_zero, Pi.zero_apply] at this; rwa [mulB1] at this
    have h2 : ∀ x, w (x * (qGenA n * qGenB n)⁻¹) + w x = 0 := by
      intro x; have := congrFun (congrArg Prod.snd hw) x
      simp only [Prod.snd_zero, Pi.zero_apply] at this; rwa [mulB1] at this
    have ha : ∀ x, w (x * qGenA n) = w x := by
      intro x; have := h1 (x * qGenA n); rw [mul_inv_cancel_right] at this
      exact (eq_of_add' K this).symm
    have hab : ∀ x, w (x * (qGenA n * qGenB n)) = w x := by
      intro x; have := h2 (x * (qGenA n * qGenB n)); rw [mul_inv_cancel_right] at this
      exact (eq_of_add' K this).symm
    have hall : ∀ g x, w (x * g) = w x := by
      apply gen_closure (fun g => ∀ x, w (x * g) = w x)
      · intro x; rw [mul_one]
      · exact ha
      · intro x
        have := hab (x * (qGenA n)⁻¹)
        rw [show x * (qGenA n)⁻¹ * (qGenA n * qGenB n) = x * qGenB n by group] at this
        rw [this]
        have := ha (x * (qGenA n)⁻¹)
        rw [inv_mul_cancel_right] at this
        exact this.symm
      · intro g h hg hh x; rw [← mul_assoc, hh, hg]
    refine ⟨w 1 • algOne K n, ?_⟩
    rw [d4_apply, mulN]
    funext g
    rw [aug_smul, aug_one, mul_one, ← hall g 1, one_mul]
  · rintro _ ⟨z, rfl⟩
    exact d3d4 K z

theorem inj_core (K : Char2Field) {n : Nat} (hn : 3 ≤ n) (u v : QAlg K n)
    (h1 : algMul K u (algHalfNormA K n)
      + algMul K v (algBasis K (qGenA n * qGenB n) + algOne K n) = 0)
    (h2 : algMul K u (algBasis K (qGenB n) + algOne K n)
      + algMul K v (algBasis K (qGenA n) + algOne K n) = 0)
    (hu : ∀ g : QElem n, g ≠ 1 → g.hasB = false → u g = 0)
    (hv : ∀ g : QElem n, g.hasB = true → v g = 0) : u = 0 ∧ v = 0 := by
  have E2 : ∀ g, u (g * (qGenB n)⁻¹) + u g + (v (g * (qGenA n)⁻¹) + v g) = 0 := by
    intro g; have := congrFun h2 g; rwa [Pi.add_apply, mulB1, mulB1] at this
  have E1 : ∀ g, algMul K u (algHalfNormA K n) g
      + (v (g * (qGenA n * qGenB n)⁻¹) + v g) = 0 := by
    intro g; have := congrFun h1 g; rwa [Pi.add_apply, mulB1] at this
  have hub : ∀ g : QElem n, g.hasB = true → u g = u (g * (qGenB n)⁻¹) := by
    intro g hg
    have := E2 g
    rw [hv g hg, hv (g * (qGenA n)⁻¹) (by simp [hasB_mul', hasB_inv', hg, hasB_A]), add_zero,
      add_zero] at this
    exact (eq_of_add' K this).symm
  have h1b : (1 : QElem n) ≠ qGenB n := by
    intro e; have := congrArg QElem.hasB e; rw [hasB_1, hasB_B] at this; exact absurd this (by simp)
  set c := u 1 with hc_def
  have hform : u = c • (algBasis K 1 + algBasis K (qGenB n)) := by
    funext g
    simp only [Pi.smul_apply, Pi.add_apply, algBasis_eq, smul_eq_mul]
    cases hg : g.hasB
    · by_cases g1 : g = 1
      · subst g1; simp [h1b, hc_def]
      · have gb : g ≠ qGenB n := by
          intro e; rw [e, hasB_B] at hg; exact absurd hg (by simp)
        rw [hu g g1 hg]; simp [g1, gb]
    · rw [hub g hg]
      have g1 : g ≠ 1 := by intro e; rw [e, hasB_1] at hg; exact absurd hg (by simp)
      by_cases gb : g = qGenB n
      · subst gb; simp [g1, hc_def]
      · have : g * (qGenB n)⁻¹ ≠ 1 := fun e => gb (mul_inv_eq_one.mp e)
        rw [hu _ this (by simp [hasB_mul', hasB_inv', hg, hasB_B])]
        simp [g1, gb]
  have huT : ∀ g, algMul K u (algHalfNormA K n) g
      = c * (algHalfNormA K n g + algHalfNormA K n ((qGenB n)⁻¹ * g)) := by
    intro g
    rw [hform, smul_algMul, add_mul', Pi.smul_apply, Pi.add_apply, basis_mul, basis_mul, inv_one,
      one_mul, smul_eq_mul]
  have hv_ainv : v (qGenA n)⁻¹ = 0 := by
    have := E1 (qGenA n)⁻¹
    rw [huT, T_ainv K hn, T_hasB K _ (by simp [hasB_mul', hasB_inv', hasB_A, hasB_B]),
      hv _ (by simp [hasB_mul', hasB_inv', hasB_A, hasB_B])] at this
    simpa using this
  have hc : c = 0 := by
    have := E1 (qGenB n)
    rw [huT, T_hasB K _ (hasB_B n), inv_mul_cancel, T_one, hv _ (hasB_B n),
      show qGenB n * (qGenA n * qGenB n)⁻¹ = (qGenA n)⁻¹ by group, hv_ainv] at this
    simpa using this
  have hu0 : u = 0 := by rw [hform, hc, zero_smul]
  refine ⟨hu0, ?_⟩
  funext g
  cases hg : g.hasB
  · have := E1 g
    rw [huT, hc, zero_mul, zero_add,
      hv _ (by simp [hasB_mul', hasB_inv', hg, hasB_A, hasB_B]), zero_add] at this
    exact this
  · exact hv g hg

noncomputable def Pm (K : Char2Field) (n : Nat) :
    (QAlg K n × QAlg K n) →ₗ[K.carrier] ({g : QElem n // g ≠ 1} → K.carrier) where
  toFun p g := if g.1.hasB then p.2 g.1 else p.1 g.1
  map_add' p q := by
    funext g; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> rfl
  map_smul' c p := by
    funext g; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> rfl

theorem card_ne_one (n : Nat) (hn : 1 ≤ n) : Fintype.card {g : QElem n // g ≠ 1} = 2 ^ n - 1 := by
  rw [Fintype.card_subtype_compl, card_q n hn, Fintype.card_subtype_eq]

theorem ker_d2_le (K : Char2Field) {n : Nat} (hn : 3 ≤ n) :
    Module.finrank K.carrier (LinearMap.ker (d2L K n)) ≤ 2 ^ n - 1 := by
  let f := (Pm K n).comp (LinearMap.ker (d2L K n)).subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨⟨u, v⟩, hx'⟩ := x
    have hd : d2L K n (u, v) = 0 := hx'
    rw [d2_apply] at hd
    have h1 := congrArg Prod.fst hd
    have h2 := congrArg Prod.snd hd
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hP : ∀ g : {g : QElem n // g ≠ 1}, (if g.1.hasB then v g.1 else u g.1) = 0 :=
      fun g => congrFun hx g
    obtain ⟨hu0, hv0⟩ := inj_core K hn u v h1 h2
      (fun g g1 hg => by have := hP ⟨g, g1⟩; simpa [hg] using this)
      (fun g hg => by
        have g1 : g ≠ 1 := by intro e; rw [e, hasB_1] at hg; exact absurd hg (by simp)
        have := hP ⟨g, g1⟩; simpa [hg] using this)
    subst hu0; subst hv0; rfl
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fintype_fun_eq_card, card_ne_one n (by omega)] at this

theorem part4 (K : Char2Field) (n : Nat) (hn : 3 ≤ n) :
        ((∀ c : K.carrier, ∃ r : QAlg K n, algAug K r = c) ∧
         (∀ r : QAlg K n, algAug K r = K.zero ↔ ∃ p, resD1 K n p = r) ∧
         (∀ p : QAlg K n × QAlg K n, resD1 K n p = algZero K n ↔ ∃ q, resD2 K n q = p) ∧
         (∀ q : QAlg K n × QAlg K n, resD2 K n q = (algZero K n, algZero K n) ↔ ∃ w, resD3 K n w = q) ∧
         (∀ w : QAlg K n, resD3 K n w = (algZero K n, algZero K n) ↔ ∃ z, resD4 K n z = w) ∧
         (∀ z : QAlg K n, resD4 K n z = algZero K n ↔ ∃ p, resD1 K n p = z)) := by
  have hn1 : 1 ≤ n := by omega
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have fA := finrank_alg K n hn1
  have fP : Module.finrank K.carrier (QAlg K n × QAlg K n) = 2 ^ n + 2 ^ n := by
    rw [Module.finrank_prod, fA]
  -- aug
  have surj : ∀ c : K.carrier, algAug K (c • algOne K n) = c := by
    intro c; rw [aug_smul, aug_one, mul_one]
  have r_aug : Module.finrank K.carrier (LinearMap.range (augL K n)) = 1 := by
    rw [LinearMap.range_eq_top.mpr (fun c => ⟨c • algOne K n, surj c⟩), finrank_top,
      Module.finrank_self]
  have rn_aug := LinearMap.finrank_range_add_finrank_ker (augL K n)
  have rn1 := LinearMap.finrank_range_add_finrank_ker (d1L K n)
  have rn2 := LinearMap.finrank_range_add_finrank_ker (d2L K n)
  have rn3 := LinearMap.finrank_range_add_finrank_ker (d3L K n)
  have rn4 := LinearMap.finrank_range_add_finrank_ker (d4L K n)
  rw [ker_aug] at rn_aug
  rw [ker_d4] at rn4
  rw [ker_d3] at rn3
  rw [fA, r_aug] at rn_aug
  rw [fA] at rn3 rn4
  rw [fP] at rn1 rn2
  have k2 := ker_d2_le K hn
  have hc : LinearMap.range (d2L K n) = LinearMap.ker (d1L K n) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨q, rfl⟩; exact d1d2 K hn q
    · omega
  have hd : LinearMap.range (d3L K n) = LinearMap.ker (d2L K n) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨q, rfl⟩; exact d2d3 K hn q
    · omega
  refine ⟨fun c => ⟨c • algOne K n, surj c⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    have := SetLike.ext_iff.mp (ker_aug (K := K) (n := n)) r
    rw [LinearMap.mem_ker, LinearMap.mem_range] at this
    exact this
  · intro p
    have := SetLike.ext_iff.mp hc.symm p
    rw [LinearMap.mem_ker, LinearMap.mem_range] at this
    exact this
  · intro q
    have := SetLike.ext_iff.mp hd.symm q
    rw [LinearMap.mem_ker, LinearMap.mem_range] at this
    exact this
  · intro w
    have := SetLike.ext_iff.mp (ker_d3 (K := K) (n := n)) w
    rw [LinearMap.mem_ker, LinearMap.mem_range] at this
    exact this
  · intro z
    have := SetLike.ext_iff.mp (ker_d4 (K := K) (n := n)) z
    rw [LinearMap.mem_ker, LinearMap.mem_range] at this
    exact this

end OMA.X196w3

theorem OMA.solution : type_of% @OMA.S_mo_85855.main := by
  intro n hn
  exact ⟨OMA.X196w3.part1 n hn, fun K => ⟨OMA.X196w3.part2 K n hn, OMA.X196w3.part3 hn,
    OMA.X196w3.part4 K n hn, OMA.X196w3.part5 K n hn⟩⟩
