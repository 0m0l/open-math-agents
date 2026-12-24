import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

alias Qa:=Option.bind_eq_some_iff
alias Qb:=Nat.mul_le_mul_left
alias Qc:=Nat.mul_le_mul_right
alias Qd:=Nat.sub_add_cancel
alias Qe:=Nat.add_le_add_right
alias Qf:=Nat.mul_lt_mul_of_pos_left
alias Qg:=List.mem_cons_of_mem
alias Qh:=dvd_mul_right
alias Qi:=mul_le_mul_of_nonneg_left
alias Qj:=Nat.mul_le_mul
alias Qk:=Nat.le_of_dvd
alias Ql:=Nat.pow_le_pow_right
alias Qm:=Nat.mul_pos
alias Qn:=List.mem_append_right
alias Qo:=Nat.le_mul_of_pos_right
alias Qp:=dvd_mul_of_dvd_left
alias Qq:=Finset.sum_le_sum_of_subset
alias Qr:=List.pairwise_append
alias Qs:=Nat.le_mul_of_pos_left
alias Qt:=ArithmeticFunction.sigma_one_apply
alias Qu:=Nat.mul_le_mul_right_iff
alias Qv:=Nat.sum_divisors_prime_pow
alias Qw:=List.pairwise_cons
alias Qx:=Nat.mul_lt_mul_of_pos_right
alias Qy:=mul_nonneg
alias Qz:=mul_le_mul_of_nonneg_right
alias Q0:=List.mem_map
alias Q1:=pow_pos
alias Q2:=List.mem_cons
alias Q3:=Finset.disjoint_left
alias Q4:=of_decide_eq_true
alias Q5:=Nat.sub_pos_of_lt
alias Q6:=List.length_eq_zero_iff
alias Q7:=Nat.zero_lt_one
alias Q8:=mul_comm
alias Q9:=Nat.mul_dvd_mul
alias QA:=Nat.add_comm
alias QB:=List.nodup_append
alias QC:=List.mem_append_left
alias QD:=Finset.sort_nodup
alias QE:=Nat.coprime_list_prod_right_iff
alias QF:=Finset.sum_insert
alias QG:=Nat.le_div_iff_mul_le
alias QH:=Finset.mem_insert
alias QI:=Finset.mem_filter
alias QJ:=dvd_mul_of_dvd_right
alias QK:=Nat.mul_dvd_mul_left
alias QL:=Nat.dvd_of_mem_divisors
alias QM:=Finset.sum_sdiff
alias QN:=Nat.add_sub_of_le
alias QO:=List.singleton_append
alias QP:=Finset.sum_range_succ
alias QQ:=Nat.le_add_right
alias QR:=Nat.gcd_dvd_left
alias QS:=Nat.dvd_prime
alias QT:=Nat.cast_nonneg
alias QU:=Nat.pow_le_pow_left
alias QV:=dvd_mul_left
alias QW:=Nat.cast_sub
alias QX:=Finset.insert_subset_insert
alias QY:=mul_le_mul
alias QZ:=div_le_div_of_nonneg_right
alias Za:=List.mem_range
alias Zb:=ArithmeticFunction.sigma_one_apply_prime_pow
alias Zc:=sub_pos
alias Zd:=Nat.gcd_dvd_right
alias Ze:=Nat.mul_dvd_mul_iff_left
alias Zf:=Nat.succ_le_succ
alias Zg:=Nat.mem_divisors
alias Zh:=Finset.sum_union
alias Zi:=Finset.prod_div_distrib
alias Zj:=Finset.mem_union
alias Zk:=Nat.mod_eq_zero_of_dvd
alias Zl:=Nat.coprime_pow_primes
alias Zm:=Finset.insert_subset
alias Zn:=List.rel_append
alias Zo:=Nat.pos_of_dvd_of_pos
alias Zp:=List.take_append_drop
alias Zq:=pow_dvd_pow
alias Zr:=Nat.le_log_of_pow_le
alias Zs:=Nat.dvd_one
alias Zt:=Bool.and_eq_true_iff
alias Zu:=Nat.mul_div_cancel
alias Zv:=Nat.Prime.factorization_pos_of_dvd
alias Zw:=Nat.succ_le_of_lt
alias Zx:=List.pairwise_map
alias Zy:=mul_dvd_mul_left
alias Zz:=Nat.le_of_not_gt
alias Z0:=List.all_eq_true
alias Z1:=Finset.mem_image
alias Z2:=Nat.dvd_sub
alias Z3:=Finset.union_subset
alias Z4:=mul_self_nonneg
alias Z5:=List.nodup_cons
alias Z6:=List.append_nil
alias Z7:=pow_nonneg
alias Z8:=lt_of_lt_of_le
alias Z9:=div_nonneg
alias ZA:=Nat.add_assoc
alias ZB:=mul_lt_mul_of_pos_right
alias ZC:=Nat.pos_of_mul_pos_left
alias ZD:=max_eq_right
alias ZE:=lt_mul_of_one_lt_right
alias ZF:=dvd_pow_self
alias ZG:=Finset.mem_insert_self
alias ZH:=List.sum_map_mul_left
alias ZI:=zero_le_one
alias ZJ:=max_eq_left
alias ZK:=le_trans
alias ZL:=Nat.zero_le
alias ZM:=Nat.sub_le_sub_right
alias ZN:=Finset.subset_insert
alias ZO:=sub_nonneg
alias ZP:=pow_add
alias ZQ:=Nat.lt_succ_of_le
alias ZR:=Nat.lt_of_sub_pos
alias ZS:=lt_irrefl
alias ZT:=Finset.mem_sdiff
alias ZU:=Finset.mem_erase
namespace FangRankSevenSharedFirstOpenCofactor


namespace OddWeirdSubproblems

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map λ (p, e) ↦ p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map λ (p, e) ↦ powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have c4 : (1 : ℚ) < p := by exact_mod_cast hp
  have f1 : (0 : ℚ) < (p : ℚ) ^ e := Q1 (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ f1 (Zc.mpr c4), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (c4 : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have f0 : (1 : ℚ) < p := by exact_mod_cast hp
  have r9 : (p : ℚ) ≤ q := by exact_mod_cast c4
  unfold limitingIndex
  rw [div_le_div_iff₀ (Zc.mpr (f0.trans_le r9)) (Zc.mpr f0)]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have f0 : (1 : ℚ) < p := by exact_mod_cast hp
  exact Z9 (by positivity) (ZO.mpr f0.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map λ x ↦ index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map λ x ↦ index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact Qy (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map λ x ↦ index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine QY (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact Qy (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (c4 : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact QY (limitingIndex_antitone hp c4) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map λ x ↦ index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨c4, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact QY ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp c4))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (a2 : ∀ x ∈ xs, p ≤ x.1)
    (e2 : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (g4 : xs.Pairwise (λ x y ↦ x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := a2 (q, e) (by simp)
    obtain ⟨a9, a0, he⟩ := e2 (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨g4, a3⟩ := Qw.mp g4
    refine ⟨hq, by omega, a9, a0, he, ih (by omega) ?_ ?_ a3⟩
    · intro z hz
      have b0 := g4 z hz
      have fv := (e2 z (Qg _ hz)).2.1
      obtain ⟨a, ha⟩ := a0
      obtain ⟨b, hb⟩ := fv
      change q < z.1 at b0
      omega
    · intro z hz
      exact e2 z (Qg _ hz)

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (λ x y ↦ x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Qm (Q1 (h x (by simp)).pos _)
      (ih (λ y hy ↦ h y (Qg _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, b0⟩ := hs
    obtain ⟨g4, a3⟩ := Qw.mp b0
    have f0 : ∀ y ∈ xs, Nat.Prime y.1 := λ y hy ↦ hp y (Qg _ hy)
    have i5 : (x.1 ^ x.2).Coprime (number xs) := by
      apply QE.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := Q0.mp hm
      exact Zl _ _ (hp x (by simp)) (f0 y hy) (g4 y hy).ne
    rw [number_cons, i5.sum_divisors_mul, ← ih ⟨f0, a3⟩,
      ← Qt, Zb (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, λ _ ↦ eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs a8 _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, a8.2.1]
    exact Q9 (Zq _ a8.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs a8 ht ih =>
    rcases Q2.mp hm with rfl | hm
    · exact ⟨x, by simp, a8⟩
    · obtain ⟨y, hy, mm⟩ := ih hm
      exact ⟨y, Qg _ hy, mm⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (i0 : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs a8 ht ih =>
    obtain ⟨hp, o9⟩ := i0
    obtain ⟨g4, a3⟩ := Qw.mp o9
    obtain ⟨mi, mh⟩ := ih ⟨λ y hy ↦ hp y (Qg _ hy), a3⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, a8.2.1] using a8.1, mi⟩
    · simp only [List.map_cons, Qw]
      refine ⟨?_, mh⟩
      intro y hy
      obtain ⟨t, gd, rfl⟩ := Q0.mp hy
      obtain ⟨z, fw, fx⟩ := exists_fit_of_mem ht gd
      simpa only [Slot.minimum, a8.2.1, fx.2.1] using g4 z fw

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, QW h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (λ t ht ↦ h t (by simp [ht])), div_mul_div_comm]

theorem tailUpper_eq {p : ℕ} (hp : 1 < p) (r : ℕ) :
    tailUpper p r = (tailNum p r : ℚ) / (tailDen p r : ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper, tailNum, tailDen]
  | succ r ih =>
    simp only [tailUpper, tailNum, tailDen, Nat.cast_mul, limitingIndex]
    rw [ih (by omega), div_mul_div_comm, QW (show 1 ≤ p by omega)]
    simp

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact Q1 (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Qm (s.upperDen_pos (h s (by simp))) (ih (λ t ht ↦ h t (by simp [ht])))

theorem tail_den_pos {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 < tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Qm (by omega) (ih (by omega))

theorem close_of_upper_le_two {b : Box} (b9 : 1 < b.next) (c2 : b.upper ≤ 2) :
    b.Closed := by
  intro xs ys ⟨i0, p7, hylen⟩ b8 hw _
  have j2 :
      ((xs ++ ys).map λ x ↦ index x.1 x.2).prod ≤ b.upper := by
    rw [List.map_append, List.prod_append, Box.upper, ← hylen]
    have h := slot_prod_upper i0
    exact QY h (tail_prod_upper b9 p7) (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans h)
  rw [coordinate_index_eq, divisorSum_eq b8, ← Nat.abundancyIndex] at j2
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (j2.trans c2)

theorem close_of_upperNum_le {b : Box} (b9 : 1 < b.next)
    (c2 : b.upperNum ≤ 2 * b.upperDen) : b.Closed := by
  intro xs ys a1 b5 hw b1
  have k2 (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, a8⟩ := exists_fit_of_mem a1.1 hs
    rw [a8.2.1]
    exact a8.1.one_lt
  have s2 : 0 < b.upperDen := Qm (slot_den_pos k2) (tail_den_pos b9 _)
  have h : b.upper ≤ 2 := by
    rw [Box.upper, slot_upper_eq k2, tailUpper_eq b9, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (b.upperNum : ℚ) / (b.upperDen : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast s2)]
    exact_mod_cast c2
  exact close_of_upper_le_two b9 h xs ys a1 b5 hw b1

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨λ x hx ↦ h.1 x (QC _ hx), (Qr.mp h.2).1⟩

theorem close_at_nondeficient_minimum {b : Box}
    (c3 : 2 * number b.minimum ≤ divisorSum b.minimum)
    (aa     : ¬ (number b.minimum).Abundant ∨ (number b.minimum).Pseudoperfect ∨
      ∃ d ∈ (number b.minimum).properDivisors, ¬ d.Deficient) :
    b.Closed := by
  intro xs ys ⟨a8, _, _⟩ b8 hw hprimitive
  have c8 : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact Qp (minimum_dvd a8) _
  have g0 : PrimeCoordinates b.minimum := minimum_valid a8 (primeCoordinates_left b8)
  have b6 : ¬ (number b.minimum).Deficient :=
    λ h ↦ (deficient_iff_divisorSum_lt g0).mp h |>.not_ge c3
  obtain b0 | b3 := lt_or_eq_of_le (Qk hw.1.pos c8)
  · exact b6 (hprimitive _ (Nat.mem_properDivisors.mpr ⟨c8, b0⟩))
  · rw [b3] at aa
    rcases aa with h | h | ⟨d, hd, h⟩
    · exact h hw.1
    · exact hw.2 h
    · exact h (hprimitive d hd)

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have o9 := ih h.2
      refine .cons ?_ o9
      intro c hc
      rcases Q2.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((Qw.mp o9).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

theorem pseudoperfect_of_excess_list {n : ℕ} {ds : List ℕ}
    (hn : 0 < n) (e1 : ds.Nodup) (t6 : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (a5 : ∑ d ∈ n.divisors, d = 2 * n + ds.sum) : n.Pseudoperfect := by
  have f9 : ∑ d ∈ ds.toFinset, d = ds.sum := by
    clear a5 t6
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd, b6⟩ := Z5.mp e1
      have n6 : d ∉ ds.toFinset := by simpa using hd
      rw [List.toFinset_cons, QF n6, List.sum_cons, ih b6]
  have b4 : ds.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (t6 d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ ds.toFinset, sdiff_subset, ?_⟩
  have k3 := QM (f := λ d : ℕ ↦ d) b4
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at a5
  omega

theorem close_minimum_eq_two {b : Box}
    (h : divisorSum b.minimum = 2 * number b.minimum) : b.Closed := by
  intro xs ys a1 b8 hw b2
  have hv : PrimeCoordinates b.minimum := minimum_valid a1.1 (primeCoordinates_left b8)
  have hp : ¬ (number b.minimum).Abundant := by
    rw [Nat.abundant_iff_sum_divisors, ← divisorSum_eq hv, h]
    exact ZS _
  exact close_at_nondeficient_minimum h.ge (Or.inl hp) xs ys a1 b8 hw b2

theorem close_minimum_witness {b : Box} {ds : List ℕ}
    (e1 : ds.Nodup) (t6 : ∀ d ∈ ds, d ∣ number b.minimum ∧ d < number b.minimum)
    (a5 : divisorSum b.minimum = 2 * number b.minimum + ds.sum) : b.Closed := by
  intro xs ys a1 b8 hw b2
  have hv : PrimeCoordinates b.minimum := minimum_valid a1.1 (primeCoordinates_left b8)
  have c3 : 2 * number b.minimum ≤ divisorSum b.minimum := by omega
  have h : (number b.minimum).Pseudoperfect := pseudoperfect_of_excess_list
    (number_pos hv.1) e1 t6 (divisorSum_eq hv ▸ a5)
  exact close_at_nondeficient_minimum c3 (Or.inr (Or.inl h)) xs ys a1 b8 hw b2

theorem close_minimum_has_nondeficient_divisor {b : Box} {d : ℕ}
    (c3 : 2 * number b.minimum ≤ divisorSum b.minimum)
    (c8 : d ∣ number b.minimum) (k1 : d < number b.minimum) (hd : ¬ d.Deficient) :
    b.Closed :=
  close_at_nondeficient_minimum c3 (Or.inr (Or.inr
    ⟨d, Nat.mem_properDivisors.mpr ⟨c8, k1⟩, hd⟩))

theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs a8 _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split a8 hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons a8 h)
      · exact Or.inr (.cons a8 h)

theorem close_split_slot {b : Box} {i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).Closed)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).Closed) :
    b.Closed := by
  intro xs ys ⟨fd, ht, hr⟩ hp hw b1
  rcases forall₂_slot_split fd hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hw b1
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hw b1

theorem close_split_next {ss : List Slot} {p r : ℕ} (a0 : Odd p)
    (d1 : (⟨ss, p + 2, r + 1⟩ : Box).Closed)
    (e9 : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  intro xs ys ⟨hx, hy, c1⟩ b5 hw b1
  cases ys with
  | nil => simp at c1
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨c4, i8, hq, j1, he, ht⟩ := hy
    change p ≤ q at c4
    by_cases b3 : q = p
    · subst q
      have a8 : Slot.Fits ⟨p, 1, false⟩ (p, e) :=
        ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by
        simp [List.append_assoc]
      rw [eq] at b5 hw b1
      exact e9 hq (xs ++ [(p, e)]) ys
        ⟨Zn hx (.cons a8 .nil), ht, by simpa using c1⟩ b5 hw b1
    · have b0 : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := a0
        obtain ⟨b, hb⟩ := j1
        omega
      exact d1 xs ((q, e) :: ys) ⟨hx, ⟨b0, i8, hq, j1, he, ht⟩, c1⟩ b5 hw b1

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (t1 : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, a9, _, he, ht⟩ := h
    have f1 : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases y2 : ys = []
    · simpa [y2, number] using f1
    · exact f1.trans_le (Qo _ (ih ht y2).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (c3 : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨a8, a3, hylen⟩ b8 hw hprimitive
  have t1 : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have j8 := number_gt_one_of_tail a3 t1
  have i0 : 0 < number xs := number_pos (primeCoordinates_left b8).1
  have c8 := minimum_dvd a8
  have b0 : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Qk i0 c8).trans_lt (by
      simpa using (Qf j8 i0))
  have d0 : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact Qp c8 _, b0⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid a8 (primeCoordinates_left b8)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ d0) |>.not_ge c3

def decrement : Coordinates → ℕ → Coordinates
  | [], _ => []
  | (p, e) :: xs, 0 => (p, e - 1) :: xs
  | x :: xs, i + 1 => x :: decrement xs i

theorem decrement_primes (xs : Coordinates) (i : ℕ) :
    (decrement xs i).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i => simp [decrement, ih i]

theorem decrement_coordinates {xs : Coordinates} (h : PrimeCoordinates xs) (i : ℕ) :
    PrimeCoordinates (decrement xs i) := by
  have a9 (ls : Coordinates) :
      (∀ x ∈ ls, Nat.Prime x.1) ↔ ∀ p ∈ ls.map Prod.fst, Nat.Prime p := by simp
  have k9 (ls : Coordinates) :
      ls.Pairwise (λ x y ↦ x.1 < y.1) ↔ (ls.map Prod.fst).Pairwise (· < ·) :=
    Zx.symm
  rw [PrimeCoordinates, a9, k9, decrement_primes]
  exact ⟨(a9 xs).mp h.1, (k9 xs).mp h.2⟩

theorem decrement_dvd (xs : Coordinates) (i : ℕ) :
    number (decrement xs i) ∣ number xs := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero =>
      simp only [decrement, number_cons]
      exact Q9 (Zq p (Nat.sub_le e 1)) dvd_rfl
    | succ i =>
      exact Q9 dvd_rfl (ih i)

theorem close_minimum_decrement {b : Box} {i : ℕ}
    (c3 : 2 * number b.minimum ≤ divisorSum b.minimum)
    (b0 : number (decrement b.minimum i) < number b.minimum)
    (ba : 2 * number (decrement b.minimum i) ≤ divisorSum (decrement b.minimum i)) :
    b.Closed := by
  intro xs ys a8 b8 hw b1
  have hv : PrimeCoordinates b.minimum := minimum_valid a8.1 (primeCoordinates_left b8)
  have hd : ¬ (number (decrement b.minimum i)).Deficient :=
    λ h ↦ (deficient_iff_divisorSum_lt (decrement_coordinates hv i)).mp h |>.not_ge ba
  exact close_minimum_has_nondeficient_divisor c3 (decrement_dvd b.minimum i)
    b0 hd xs ys a8 b8 hw b1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def witnessOk (n s : ℕ) (ds : List ℕ) : Bool :=
  ds.all (λ d ↦ decide (d ∣ n ∧ d < n)) && tightlySorted ds && decide (s = 2 * n + ds.sum)

theorem witnessOk_closes {b : Box} {ds : List ℕ}
    (h : witnessOk (number b.minimum) (divisorSum b.minimum) ds = true) :
    b.Closed := by
  simp only [witnessOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact close_minimum_witness (tightlySorted_nodup h.1.2) (by simpa using h.1.1) h.2

def decrementOk (fs : Coordinates) (i : ℕ) : Bool :=
  let ds := decrement fs i
  decide (number ds < number fs ∧ 2 * number ds ≤ divisorSum ds)

def minimumOk (witness : ℕ → List ℕ) (b : Box) : Bool :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  decide (0 < b.remaining) || decide (s = 2 * n) ||
    (List.range b.slots.length).any (decrementOk b.minimum) || witnessOk n s (witness n)

theorem minimumOk_closes {witness : ℕ → List ℕ} {b : Box}
    (c3 : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumOk witness b = true) : b.Closed := by
  simp only [minimumOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact close_minimum_with_tail h c3
  · exact close_minimum_eq_two h
  · obtain ⟨i, _, hi⟩ := h
    simp only [decrementOk, decide_eq_true_eq] at hi
    exact close_minimum_decrement c3 hi.1 hi.2
  · exact witnessOk_closes h

def chooseSlot (b : Box) : Option ℕ :=
  ((b.slots.zipIdx.filter (λ (s, _) ↦ !s.fixed)).foldl
    (λ   best (s, i) ↦
      let key := s.prime ^ (s.exponent + 1)
      if (b.remaining == 0 || key < b.next) && key < best.1
      then (key, some i) else best)
    (b.slots.foldl (λ n s ↦ max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

def replay (witness : ℕ → List ℕ) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk witness b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else match (chooseSlot b).bind (λ i ↦ b.slots[i]?.map (λ s ↦ (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      replay witness fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      replay witness fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        replay witness fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          replay witness fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem replay_closes {witness : ℕ → List ℕ} {fuel : ℕ} {b : Box}
    (a2 : 1 < b.next) (a0 : Odd b.next) (h : replay witness fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [replay] at h
  | succ fuel ih =>
    rw [replay] at h
    split at h
    · exact minimumOk_closes ‹_› h
    split at h
    · exact close_of_upperNum_le a2 ‹_›
    split at h
    next i s hs =>
      have hi : b.slots[i]? = some s := by
        have hb := Qa.mp hs
        obtain ⟨j, _, hj⟩ := hb
        cases hg : b.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Zt.mp h
        exact close_split_slot hi hf (ih a2 a0 h₁) (ih a2 a0 h₂)
    next =>
      rcases b with ⟨ss, p, r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨d1, e9⟩ := Zt.mp h
        have d9 : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := a0
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have f2 : 1 < p + 2 := by dsimp at a2; omega
        apply close_split_next a0 (ih f2 d9 d1)
        intro hp
        exact ih f2 d9 (by simpa only [if_pos hp.minFac_eq] using e9)

def slotEqual (a b : Slot) : Bool :=
  decide ((a.prime, a.exponent, a.fixed) = (b.prime, b.exponent, b.fixed))

theorem slotEqual_iff_eq (a b : Slot) : slotEqual a b = true ↔ a = b := by
  cases a; cases b; simp [slotEqual, Slot.mk.injEq]

def slotsEqual : List Slot → List Slot → Bool
  | [], [] => true
  | a :: as, b :: bs => slotEqual a b && slotsEqual as bs
  | _, _ => false

theorem slotsEqual_iff_eq (as bs : List Slot) : slotsEqual as bs = true ↔ as = bs := by
  induction as generalizing bs <;> cases bs <;>
    simp [slotsEqual, slotEqual_iff_eq, *]

def boxEqual (a b : Box) : Bool :=
  slotsEqual a.slots b.slots && decide (a.next = b.next) && decide (a.remaining = b.remaining)

theorem boxEqual_iff_eq (a b : Box) : boxEqual a b = true ↔ a = b := by
  cases a; cases b; simp [boxEqual, slotsEqual_iff_eq, Box.mk.injEq, and_assoc]

def replayWithCuts (witness : ℕ → List ℕ) (cut : Box → Bool) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if cut b then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk witness b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else match (chooseSlot b).bind (λ i ↦ b.slots[i]?.map (λ s ↦ (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      replayWithCuts witness cut fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      replayWithCuts witness cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        replayWithCuts witness cut fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          replayWithCuts witness cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem replayWithCuts_closes {witness : ℕ → List ℕ} {cut : Box → Bool} {fuel : ℕ} {b : Box}
    (e8 : ∀ box, cut box = true → box.Closed)
    (a2 : 1 < b.next) (a0 : Odd b.next) (h : replayWithCuts witness cut fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [replayWithCuts] at h
  | succ fuel ih =>
    rw [replayWithCuts] at h
    split at h
    · exact e8 b ‹_›
    split at h
    · exact minimumOk_closes ‹_› h
    split at h
    · exact close_of_upperNum_le a2 ‹_›
    split at h
    next i s hs =>
      have hi : b.slots[i]? = some s := by
        obtain ⟨j, _, hj⟩ := Qa.mp hs
        cases hg : b.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Zt.mp h
        exact close_split_slot hi hf (ih a2 a0 h₁) (ih a2 a0 h₂)
    next =>
      rcases b with ⟨ss, p, r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨d1, e9⟩ := Zt.mp h
        have d9 : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := a0
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have f2 : 1 < p + 2 := by dsimp at a2; omega
        apply close_split_next a0 (ih f2 d9 d1)
        intro hp
        exact ih f2 d9 (by simpa only [if_pos hp.minFac_eq] using e9)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open scoped BigOperators

/-- The prime factorization of `n` as an increasing list of prime and exponent pairs. -/
def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (λ p ↦ (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (λ x y ↦ x.1 < y.1) := by
  simpa only [primeCoordinates, Zx] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (QD _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (λ x ↦ x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem primeCoordinates_sigma {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (λ x ↦ ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i)).prod =
      ArithmeticFunction.sigma 1 n := by
  rw [primeCoordinates_prod_map,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp

/-- A nonzero natural number has an exact increasing coordinate list for its
prime powers and divisor sum. When the number is odd, so is every row prime. -/
theorem exists_primeCoordinates {n : ℕ} (hn : n ≠ 0) :
    ∃ xs : List (ℕ × ℕ),
      xs.Pairwise (λ x y ↦ x.1 < y.1) ∧
      (∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 ∧ (Odd n → Odd x.1)) ∧
      xs.length = n.primeFactors.card ∧
      (xs.map (λ x ↦ x.1 ^ x.2)).prod = n ∧
      (xs.map (λ x ↦ ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i)).prod =
        ArithmeticFunction.sigma 1 n := by
  refine ⟨primeCoordinates n, primeCoordinates_pairwise n, ?_,
    primeCoordinates_length n, primeCoordinates_prod hn, primeCoordinates_sigma hn⟩
  intro x hx
  exact ⟨(primeCoordinates_prime_pos hx).1, (primeCoordinates_prime_pos hx).2,
    λ ho ↦ primeCoordinates_odd ho hx⟩

/-- The first two coordinates in the branch with exact valuation one at three
and a factor of five. All remaining coordinates start at seven. -/
theorem primeCoordinates_three_one_five {n : ℕ} (a0 : Odd n)
    (q1 : n.factorization 3 = 1) (bz : 5 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, 1) :: (5, n.factorization 5) :: xs ∧
      0 < n.factorization 5 ∧ ∀ x ∈ xs, 7 ≤ x.1 := by
  have hn : n ≠ 0 := by
    rcases a0 with ⟨k, hk⟩
    omega
  have h3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, q1]
    decide
  have h5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, bz, hn⟩
  have ov : 5 ∈ n.primeFactors.erase 3 := ZU.mpr ⟨by decide, h5⟩
  let tail := (n.primeFactors.erase 3).erase 5
  have a3 (p : ℕ) (hp : p ∈ tail) : 7 ≤ p := by
    have ⟨nf, f0⟩ := ZU.mp hp
    have ⟨s9, en⟩ := ZU.mp f0
    have pq := (Nat.prime_of_mem_primeFactors en).one_lt
    obtain ⟨k, hk⟩ := a0.of_dvd_nat (Nat.dvd_of_mem_primeFactors en)
    omega
  have dg : ∀ p ∈ insert 5 tail, 3 ≤ p := by
    intro p hp
    rcases QH.mp hp with rfl | hp
    · decide
    · exact (by decide : 3 ≤ 7).trans (a3 p hp)
  have df : ∀ p ∈ tail, 5 ≤ p := λ p hp ↦ (by decide : 5 ≤ 7).trans (a3 p hp)
  have es : 3 ∉ insert 5 tail := by
    intro h
    rcases QH.mp h with h | h
    · contradiction
    · have := a3 3 h
      omega
  have ni : 5 ∉ tail := by
    intro h
    exact (ZU.mp h).1 rfl
  have kg : n.primeFactors = insert 3 (insert 5 tail) := by
    rw [show insert 5 tail = n.primeFactors.erase 3 from Finset.insert_erase ov,
      Finset.insert_erase h3]
  refine ⟨tail.sort.map (λ p ↦ (p, n.factorization p)), ?_,
    Zv (by decide) hn bz, ?_⟩
  · rw [primeCoordinates, kg, Finset.sort_insert (· ≤ ·) dg es,
      Finset.sort_insert (· ≤ ·) df ni]
    simp [q1]
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Q0.mp hx
    exact a3 p ((Finset.mem_sort (· ≤ ·)).mp hp)

/-- The ordered prime coordinates of an odd multiple of three begin with
the exact valuation at three. -/
theorem primeCoordinates_three {n : ℕ} (a0 : Odd n) (q1 : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, q1, a0.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have a3 (p : ℕ) (f0 : p ∈ tail) : 5 ≤ p := by
    obtain ⟨t1, d0⟩ := ZU.mp f0
    have g0 := (Nat.prime_of_mem_primeFactors d0).one_lt
    obtain ⟨k, hk⟩ := a0.of_dvd_nat (Nat.dvd_of_mem_primeFactors d0)
    omega
  have a2 : ∀ p ∈ tail, 3 ≤ p := λ p f0 ↦ (show 3 ≤ 5 by decide).trans (a3 p f0)
  have es : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (λ p ↦ (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) a2 es]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Q0.mp hx
    exact a3 p ((Finset.mem_sort (· ≤ ·)).mp hp)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- The product of the least possible distinct odd primes after the slots. -/
def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailMinimum (p + 2) r

theorem tailMinimum_mono {p q : ℕ} (c4 : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r generalizing p q with
  | zero => simp [tailMinimum]
  | succ r ih => exact Qj c4 (ih (by omega))

theorem tailMinimum_le_number {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    tailMinimum p ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [tailMinimum, number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨c4, _, a9, _, he, ht⟩ := h
    rw [number_cons]
    simp only [List.length_cons, tailMinimum]
    refine Qj (c4.trans ?_) ?_
    · simpa using (Ql a9.pos (show 1 ≤ e by omega))
    · exact (tailMinimum_mono (show p + 2 ≤ q + 2 by omega) _).trans (ih ht)

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closeBelow_of_minimum_ge {b : Box} {B : ℕ}
    (hB : B ≤ number b.minimum * tailMinimum b.next b.remaining) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ b5 b0 hw _
  have fz : 0 < number xs := number_pos (primeCoordinates_left b5).1
  have hx : number b.minimum ≤ number xs := Qk fz (minimum_dvd hf)
  have s5 := tailMinimum_le_number ht
  rw [hy] at s5
  rw [number_append] at b0
  exact b0.not_ge (hB.trans (Qj hx s5))

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  λ xs ys hm hv _ hw hp ↦ h xs ys hm hv hw hp

/-- A root with no fixed coordinates covers every odd integer of the given
support, and the lower product bound rules out sufficiently long supports. -/
theorem noPrimitiveWeirdBelow_of_roots {B k : ℕ}
    (a7 : B ≤ tailMinimum 3 (k + 1))
    (eb : ∀ r ≤ k, (⟨[], 3, r⟩ : Box).ClosedBelow B)
    {n : ℕ} (hn : n < B) (ho : Odd n) (hw : n.Weird)
    (b2 : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  obtain ⟨ys, g4, a9, _, j2, _⟩ := exists_primeCoordinates ho.pos.ne'
  have e2 (x : ℕ × ℕ) (hx : x ∈ ys) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 :=
    ⟨(a9 x hx).1, (a9 x hx).2.2 ho, (a9 x hx).2.1⟩
  have ht : TailFits 3 ys := by
    apply tailFits_of_sorted (by decide : 2 < 3) _ e2 g4
    intro x hx
    have hp := ((e2 x hx).1.one_lt)
    obtain ⟨a, ha⟩ := (e2 x hx).2.1
    omega
  have b3 : number ys = n := j2
  have s0      : ys.length ≤ k := by
    by_contra! hl
    have t3    : ∀ s t : ℕ, s ≤ t → ∀ p : ℕ, 0 < p →
        tailMinimum p s ≤ tailMinimum p t := by
      intro s t h
      induction h with
      | refl => intros; rfl
      | @step t h ih =>
        intro p hp
        exact (ih p hp).trans (by
          rw [tailMinimum]
          exact (tailMinimum_mono (show p ≤ p + 2 by omega) t).trans
            (Qs _ hp))
    have hh := a7.trans ((t3 _ _ (by omega) 3 (by decide)).trans
      (tailMinimum_le_number ht))
    omega
  exact eb ys.length s0 [] ys ⟨.nil, ht, rfl⟩
    ⟨λ x hx ↦ (a9 x hx).1, g4⟩ (b3.symm ▸ hn)
    (b3.symm ▸ hw) (b3.symm ▸ b2)

def replayBelow (B : ℕ) (witness : ℕ → List ℕ) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if B ≤ number b.minimum * tailMinimum b.next b.remaining then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk witness b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else match (chooseSlot b).bind (λ i ↦ b.slots[i]?.map (λ s ↦ (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      replayBelow B witness fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      replayBelow B witness fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        replayBelow B witness fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          replayBelow B witness fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem closeBelow_split_slot {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys ⟨fd, ht, hr⟩ hp b0 hw b1
  rcases forall₂_slot_split fd hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp b0 hw b1
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp b0 hw b1

theorem closeBelow_split_next {ss : List Slot} {B p r : ℕ} (a0 : Odd p)
    (d1 : (⟨ss, p + 2, r + 1⟩ : Box).ClosedBelow B)
    (e9 : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, c1⟩ b5 b0 hw b1
  cases ys with
  | nil => simp at c1
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨c4, i8, hq, j1, he, ht⟩ := hy
    change p ≤ q at c4
    by_cases b3 : q = p
    · subst q
      have a8 : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at b5 b0 hw b1
      exact e9 hq (xs ++ [(p, e)]) ys
        ⟨Zn hx (.cons a8 .nil), ht, by simpa using c1⟩ b5 b0 hw b1
    · have gn : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := a0
        obtain ⟨b, hb⟩ := j1
        omega
      exact d1 xs ((q, e) :: ys) ⟨hx, ⟨gn, i8, hq, j1, he, ht⟩, c1⟩
        b5 b0 hw b1

theorem replayBelow_closes {B : ℕ} {witness : ℕ → List ℕ} {fuel : ℕ} {b : Box}
    (a2 : 1 < b.next) (a0 : Odd b.next) (h : replayBelow B witness fuel b = true) :
    b.ClosedBelow B := by
  induction fuel generalizing b with
  | zero => simp [replayBelow] at h
  | succ fuel ih =>
    rw [replayBelow] at h
    split at h
    · exact closeBelow_of_minimum_ge ‹_›
    split at h
    · exact closedBelow_of_closed (minimumOk_closes ‹_› h) B
    split at h
    · exact closedBelow_of_closed (close_of_upperNum_le a2 ‹_›) B
    split at h
    next i s hs =>
      have hi : b.slots[i]? = some s := by
        obtain ⟨j, _, hj⟩ := Qa.mp hs
        cases hg : b.slots[j]? <;> simp_all
      split at h
      · contradiction
      · have hf : s.fixed = false := by simp_all
        obtain ⟨h₁, h₂⟩ := Zt.mp h
        exact closeBelow_split_slot hi hf (ih a2 a0 h₁) (ih a2 a0 h₂)
    next =>
      rcases b with ⟨ss, p, r⟩
      cases r with
      | zero => contradiction
      | succ r =>
        obtain ⟨d1, e9⟩ := Zt.mp h
        have d9 : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := a0
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have f2 : 1 < p + 2 := by dsimp at a2; omega
        apply closeBelow_split_next a0 (ih f2 d9 d1)
        intro hp
        exact ih f2 d9 (by simpa only [if_pos hp.minFac_eq] using e9)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- A rank list specifies a lower bound for each initial prime coordinate.
When fewer coordinates occur, the unused lower bounds have no effect. -/
def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

def gapOk (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all (λ j ↦ decide ((lo + j).minFac ≠ lo + j))

def floorSteps : List ℕ → Bool
  | p :: q :: ps => gapOk (p + 2) q && floorSteps (q :: ps)
  | _ => true

theorem no_prime_of_gapOk {lo hi q : ℕ} (h : gapOk lo hi = true)
    (a2 : lo ≤ q) (f7 : q < hi) (hp : q.Prime) : False := by
  simp only [gapOk, List.all_eq_true, decide_eq_true_eq] at h
  have hn := h (q - lo) (Za.mpr (by omega))
  rw [show lo + (q - lo) = q by omega] at hn
  exact hn hp.minFac_eq

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨a2, k0, a9, a0, he, ht⟩ := h
    exact ⟨hp.trans a2, k0, a9, a0, he, ht⟩

theorem tailFits_gap {p q : ℕ} {xs : Coordinates} (h : gapOk p q = true) (ht : TailFits p xs) :
    TailFits q xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨a2, k0, a9, a0, he, hx⟩ := ht
    have hq : q ≤ r := Zz λ b0 ↦ no_prime_of_gapOk h a2 b0 a9
    exact ⟨hq, k0, a9, a0, he, hx⟩

theorem rankFloor_of_steps {p : ℕ} {ps : List ℕ} {xs : Coordinates}
    (u2 : floorSteps (p :: ps) = true) (ht : TailFits p xs) : RankFloor (p :: ps) xs := by
  induction ps generalizing p xs with
  | nil =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      exact ⟨ht.1, trivial⟩
  | cons r ps ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨c4, _, _, _, _, ht⟩ := ht
      obtain ⟨hg, b9⟩ := Zt.mp u2
      refine ⟨c4, ih b9 ?_⟩
      exact tailFits_gap hg (tailFits_weaken (by omega : p + 2 ≤ q + 2) ht)

theorem number_ge_floor_product {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (c1 : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2) : ps.prod ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (λ x hx ↦ (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at c1
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨d7, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have c4 : p ≤ q ^ e := d7.trans (by
        simpa using Ql hq.pos (show 1 ≤ e by omega))
      exact Qj c4
        (ih ht (by simpa using c1) (λ y hy ↦ hp y (Qg _ hy)))

theorem one_le_limitingIndex {p : ℕ} (hp : 1 < p) : 1 ≤ limitingIndex p := by
  have f0 : (1 : ℚ) < p := by exact_mod_cast hp
  unfold limitingIndex
  rw [le_div_iff₀ (Zc.mpr f0)]
  linarith

theorem floorIndex_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p) :
    1 ≤ (ps.map limitingIndex).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_limitingIndex (hp p (by simp)))
      (ih (λ q hq ↦ hp q (by simp [hq])))

theorem floorIndex_upper {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (c1 : xs.length ≤ ps.length)
    (hp : ∀ p ∈ ps, 1 < p) :
    (xs.map λ x ↦ index x.1 x.2).prod ≤ (ps.map limitingIndex).prod := by
  induction ps generalizing xs with
  | nil =>
    have hn : xs = [] := by simpa using c1
    simp [hn]
  | cons p ps ih =>
    cases xs with
    | nil => exact floorIndex_ge_one hp
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨c4, ht⟩ := hr
      have f0 := hp p (by simp)
      have hq : 1 < q := f0.trans_le c4
      exact QY ((index_le_limitingIndex hq).trans (limitingIndex_antitone f0 c4))
        (ih ht (by simpa using c1) (λ r hr ↦ hp r (by simp [hr])))
        (coordinate_prod_nonneg _) (limitingIndex_nonneg f0)

private def roughFloors : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

/-- Fang's two starting primes are sufficient below 10^21. The bound uses
the smallest possible ordered support and the limiting prime-power indices. -/
theorem smallOddAbundant_has_three_or_five {n : ℕ} (hn : n < 10 ^ 21)
    (ho : Odd n) (ha : n.Abundant) : 3 ∣ n ∨ 5 ∣ n := by
  by_contra! h
  obtain ⟨xs, g4, b5, _, j2, _⟩ := exists_primeCoordinates ho.pos.ne'
  have e4 : number xs = n := j2
  have ht : TailFits 7 xs := by
    apply tailFits_of_sorted (by decide : 2 < 7) _ _ g4
    · intro x hx
      have a9 := (b5 x hx).1
      have ng := (b5 x hx).2.2 ho
      have hd : x.1 ∣ n := by
        have f1 : x.1 ^ x.2 ∣ number xs := by
          apply List.dvd_prod (Q0.mpr ⟨x, hx, rfl⟩)
        have he := (b5 x hx).2.1
        exact (ZF _ he.ne').trans (e4 ▸ f1)
      have h3 : x.1 ≠ 3 := λ eq ↦ h.1 (eq ▸ hd)
      have h5 : x.1 ≠ 5 := λ eq ↦ h.2 (eq ▸ hd)
      have hp := a9.one_lt
      obtain ⟨k, hk⟩ := ng
      omega
    · intro x hx
      obtain ⟨hp, he, a0⟩ := b5 x hx
      exact ⟨hp, a0 ho, he⟩
  have c1 : xs.length ≤ roughFloors.length := by
    by_contra! hl
    have hr : RankFloor (roughFloors ++ [61]) xs :=
      rankFloor_of_steps (by decide +kernel) ht
    have hb := number_ge_floor_product hr (by simp; omega) (λ x hx ↦
      ⟨(b5 x hx).1, (b5 x hx).2.1⟩)
    have hh : 10 ^ 21 ≤ (roughFloors ++ [61]).prod := by decide +kernel
    rw [e4] at hb
    omega
  have hr : RankFloor roughFloors xs := rankFloor_of_steps (by decide +kernel) ht
  have c2 := floorIndex_upper hr c1 (by
    intro p hp
    simp only [roughFloors, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have av : (roughFloors.map limitingIndex).prod < 2 := by decide +kernel
  rw [coordinate_index_eq, divisorSum_eq ⟨λ x hx ↦ (b5 x hx).1, g4⟩,
    e4, ← Nat.abundancyIndex] at c2
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp ha).not_ge (c2.trans av.le)

theorem support_lt_of_floor_product {p B n : ℕ} {ps : List ℕ}
    (hn : n < B) (ho : Odd n) (hp : 2 < p)
    (v5 : ∀ q ∈ n.primeFactors, p ≤ q)
    (u2 : floorSteps (p :: ps) = true)
    (j2 : B ≤ (p :: ps).prod) :
    n.primeFactors.card < (p :: ps).length := by
  let xs := primeCoordinates n
  have e2 (x : ℕ × ℕ) (hx : x ∈ xs) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have h := primeCoordinates_prime_pos hx
    exact ⟨h.1, primeCoordinates_odd ho hx, h.2⟩
  have ht : TailFits p xs := by
    apply tailFits_of_sorted hp _ e2 (primeCoordinates_pairwise n)
    intro x hx
    obtain ⟨q, e⟩ := x
    exact v5 q (mem_primeCoordinates.mp hx).1
  have hr := rankFloor_of_steps u2 ht
  have c1 : xs.length = n.primeFactors.card := primeCoordinates_length n
  have b3 : number xs = n := primeCoordinates_prod ho.pos.ne'
  by_contra! hc
  have h := number_ge_floor_product hr (by omega) (λ x hx ↦
    ⟨(e2 x hx).1, (e2 x hx).2.2⟩)
  omega

private def floorTo61 : List ℕ := 5 :: roughFloors ++ [61]

theorem oddBelow10Pow21_primeFactors_card_le_sixteen {n : ℕ}
    (hn : n < 10 ^ 21) (ho : Odd n) : n.primeFactors.card ≤ 16 := by
  have hf (q : ℕ) (hq : q ∈ n.primeFactors) : 3 ≤ q := by
    have a9 := Nat.prime_of_mem_primeFactors hq
    obtain ⟨k, hk⟩ := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
    have g0 := a9.one_lt
    omega
  have h := support_lt_of_floor_product (ps := floorTo61) hn ho (by decide) hf
    (by decide +kernel) (by decide +kernel)
  have qb : n.primeFactors.card < 17 := by simpa [floorTo61, roughFloors] using h
  omega

theorem coprimeThreeOddBelow10Pow21_primeFactors_card_le_fifteen {n : ℕ}
    (hn : n < 10 ^ 21) (ho : Odd n) (h3 : ¬ 3 ∣ n) : n.primeFactors.card ≤ 15 := by
  have hf (q : ℕ) (hq : q ∈ n.primeFactors) : 5 ≤ q := by
    have a9 := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨k, hk⟩ := ho.of_dvd_nat hd
    have g0 := a9.one_lt
    have kf : q ≠ 3 := λ b3 ↦ h3 (b3 ▸ hd)
    omega
  have h := support_lt_of_floor_product (ps := roughFloors ++ [61]) hn ho (by decide) hf
    (by decide +kernel) (by decide +kernel)
  have qc : n.primeFactors.card < 16 := by simpa [roughFloors] using h
  omega

theorem coprimeThree_oddAbundant_primeFactors_card_ge_seven {n : ℕ} (ho : Odd n)
    (ha : n.Abundant) (h3 : ¬ 3 ∣ n) : 7 ≤ n.primeFactors.card := by
  by_contra! hc
  let xs := primeCoordinates n
  have e2 (x : ℕ × ℕ) (hx : x ∈ xs) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have h := primeCoordinates_prime_pos hx
    exact ⟨h.1, primeCoordinates_odd ho hx, h.2⟩
  have ht : TailFits 5 xs := by
    apply tailFits_of_sorted (by decide : 2 < 5) _ e2 (primeCoordinates_pairwise n)
    intro x hx
    obtain ⟨p, e⟩ := x
    have hd := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1
    have hp : p ≠ 3 := λ b3 ↦ h3 (b3 ▸ hd)
    have a2 := (e2 (p, e) hx).1.one_lt
    obtain ⟨a, ha⟩ := (e2 (p, e) hx).2.1
    omega
  have hf : RankFloor [5, 7, 11, 13, 17, 19] xs :=
    rankFloor_of_steps (by decide +kernel) ht
  have c1 : xs.length ≤ 6 := by
    have h := primeCoordinates_length n
    change xs.length = n.primeFactors.card at h
    omega
  have h := floorIndex_upper hf c1 (by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have he : number xs = n := primeCoordinates_prod ho.pos.ne'
  rw [coordinate_index_eq, divisorSum_eq ⟨λ x hx ↦ (e2 x hx).1,
    primeCoordinates_pairwise n⟩, he, ← Nat.abundancyIndex] at h
  have b0 : ([5, 7, 11, 13, 17, 19].map limitingIndex).prod < 2 := by decide +kernel
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp ha).not_ge (h.trans b0.le)

/-- Exact ranked bound using the five smallest permitted prime divisors. -/
theorem oddCoprimeThreeAtMostFive_abundancyIndex_le {n : ℕ} (ho : Odd n)
    (h3 : ¬ 3 ∣ n) (hc : n.primeFactors.card ≤ 5) :
    n.abundancyIndex ≤ (5 / 4) * (7 / 6) * (11 / 10) * (13 / 12) * (17 / 16) := by
  let xs := primeCoordinates n
  have e2 (x : ℕ × ℕ) (hx : x ∈ xs) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have h := primeCoordinates_prime_pos hx
    exact ⟨h.1, primeCoordinates_odd ho hx, h.2⟩
  have ht : TailFits 5 xs := by
    apply tailFits_of_sorted (by decide : 2 < 5) _ e2 (primeCoordinates_pairwise n)
    intro x hx
    obtain ⟨p, e⟩ := x
    have hd := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1
    have hp : p ≠ 3 := λ b3 ↦ h3 (b3 ▸ hd)
    have a2 := (e2 (p, e) hx).1.one_lt
    obtain ⟨a, ha⟩ := (e2 (p, e) hx).2.1
    omega
  have hf : RankFloor [5, 7, 11, 13, 17] xs :=
    rankFloor_of_steps (by decide +kernel) ht
  have c1 : xs.length ≤ 5 := (primeCoordinates_length n).symm ▸ hc
  have h := floorIndex_upper hf c1 (by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide)
  have he : number xs = n := primeCoordinates_prod ho.pos.ne'
  rw [coordinate_index_eq, divisorSum_eq ⟨λ x hx ↦ (e2 x hx).1,
    primeCoordinates_pairwise n⟩, he, ← Nat.abundancyIndex] at h
  exact h.trans (by decide +kernel)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

/-- Scaling a representing subset preserves distinctness and proper divisibility. -/
theorem pseudoperfectOfDvd {d n : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (hp : d.Pseudoperfect) : n.Pseudoperfect := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨_, s, b4, a5⟩ := hp
  have hk := ZC hn
  let scale : ℕ ↪ ℕ := ⟨(· * k), λ _ _ h ↦ Nat.eq_of_mul_eq_mul_right hk h⟩
  refine ⟨hn, s.map scale, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨oo, km⟩ := Nat.mem_properDivisors.mp (b4 ha)
    exact Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right oo k, Qx km hk⟩
  · rw [sum_map]
    change (∑ a ∈ s, a * k) = d * k
    rw [← sum_mul, a5]

/-- Choose the least nondeficient divisor. A perfect divisor already gives a
pseudoperfect representation, so the selected divisor is weird and primitive.
The relation `d ∣ n` lets callers transfer their own restrictions. -/
theorem primitiveWeirdDivisor {n : ℕ} (hw : n.Weird) :
    ∃ d : ℕ, d ∣ n ∧ d.Weird ∧ ∀ k ∈ d.properDivisors, k.Deficient := by
  have x2 : ∃ d : ℕ, d ∣ n ∧ ¬ d.Deficient :=
    ⟨n, dvd_rfl, λ h ↦ (not_lt_of_gt hw.1) h⟩
  let d := Nat.find x2
  have hd : d ∣ n := (Nat.find_spec x2).1
  have b6 : ¬ d.Deficient := (Nat.find_spec x2).2
  have k0 : 0 < d := Zo hd hw.1.pos
  have bu : ¬ d.Pseudoperfect := λ hp ↦ hw.2 (pseudoperfectOfDvd hw.1.pos hd hp)
  refine ⟨d, hd, ⟨?_, bu⟩, ?_⟩
  · by_contra nh
    exact bu (((Nat.perfect_iff_not_abundant_and_not_deficient k0.ne).2
      ⟨nh, b6⟩).pseudoperfect)
  · intro k hk
    obtain ⟨nm, b0⟩ := Nat.mem_properDivisors.mp hk
    by_contra! gz
    exact (not_le_of_gt b0) (Nat.find_min' x2 ⟨nm.trans hd, gz⟩)

/-- The target's set cardinality counts precisely the distinct prime factors. -/
theorem primeDivisorNcard (n : ℕ) :
    {p : ℕ | p ∈ n.divisors ∧ p.Prime}.ncard = n.primeFactors.card := by
  have hs : {p : ℕ | p ∈ n.divisors ∧ p.Prime} = (n.primeFactors : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Nat.mem_primeFactors, Zg]
    tauto
  rw [hs, Set.ncard_coe_finset]

/-- A primitive-abundant exclusion through five distinct primes suffices for
the first Erdős 470 variant. -/
theorem atLeastSixOfPrimitive
    (verify : ∀ m : ℕ, Odd m → m.Abundant → m.primeFactors.card ≤ 5 →
      (∀ d ∈ m.properDivisors, d.Deficient) → m.Pseudoperfect) :
    ∀ n : ℕ, Odd n → n.Weird → 6 ≤ {p : ℕ | p ∈ n.divisors ∧ p.Prime}.ncard := by
  intro n ho hw
  rw [primeDivisorNcard]
  by_contra! hc
  obtain ⟨d, hd, p0, b2⟩ := primitiveWeirdDivisor hw
  have i7 := Finset.card_le_card (Nat.primeFactors_mono hd hw.1.pos.ne')
  exact p0.2 (verify d (ho.of_dvd_nat hd) p0.1 (by omega) b2)

/-- The strict cutoff also passes to the primitive divisor. -/
theorem noOddWeirdBelowOfPrimitive {B : ℕ}
    (verify : ∀ m < B, Odd m → m.Abundant →
      (∀ d ∈ m.properDivisors, d.Deficient) → m.Pseudoperfect) :
    ∀ n < B, Odd n → ¬ n.Weird := by
  intro n hn ho hw
  obtain ⟨d, hd, p0, b2⟩ := primitiveWeirdDivisor hw
  have b0 := (Qk hw.1.pos hd).trans_lt hn
  exact p0.2 (verify d b0 (ho.of_dvd_nat hd) p0.1 b2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- Start sorted coordinates at a known least prime divisor. -/
theorem primeCoordinates_start {n p : ℕ} (hm : p ∈ n.primeFactors)
    (hp : ∀ q ∈ n.primeFactors, p ≤ q) :
    ∃ xs, primeCoordinates n = (p, n.factorization p) :: xs := by
  let rest := n.primeFactors.erase p
  have a2 : ∀ q ∈ rest, p ≤ q := λ q hq ↦ hp q (ZU.mp hq).2
  have e5 : p ∉ rest := Finset.notMem_erase _ _
  refine ⟨rest.sort.map (λ q ↦ (q, n.factorization q)), ?_⟩
  rw [primeCoordinates, ← Finset.insert_erase hm, Finset.sort_insert (· ≤ ·) a2 e5]
  rfl

theorem fangRoots_cover {n : ℕ} (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant) :
    ∃ p a ys, (p = 3 ∨ p = 5) ∧
      primeCoordinates n = [(p, a)] ++ ys ∧
      Slot.Fits ⟨p, 1, false⟩ (p, a) ∧ TailFits (p + 2) ys ∧
      ys.length + 1 = n.primeFactors.card := by
  have ow := smallOddAbundant_has_three_or_five hn ho ha
  let p := if 3 ∣ n then 3 else 5
  have hp : p = 3 ∨ p = 5 := by unfold p; split <;> simp
  have a9 : p.Prime := by
    rcases hp with h | h <;> rw [h] <;> decide
  have hd : p ∣ n := by
    unfold p
    split <;> rename_i h
    · exact h
    · exact ow.resolve_left h
  have hm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨a9, hd, ho.pos.ne'⟩
  have ew (q : ℕ) (hq : q ∈ n.primeFactors) : p ≤ q := by
    have ct := Nat.prime_of_mem_primeFactors hq
    have bn := Nat.dvd_of_mem_primeFactors hq
    have g0 := ct.one_lt
    obtain ⟨i, hi⟩ := ho.of_dvd_nat bn
    unfold p
    split <;> rename_i h
    · omega
    · have t1 : q ≠ 3 := λ he ↦ h (he ▸ bn)
      omega
  obtain ⟨ys, b3⟩ := primeCoordinates_start hm ew
  let a := n.factorization p
  have c1 : ys.length + 1 = n.primeFactors.card := by
    have h := primeCoordinates_length n
    rw [b3, List.length_cons] at h
    exact h
  have o9 := primeCoordinates_pairwise n
  rw [b3, Qw] at o9
  have hx (x : ℕ × ℕ) (hx : x ∈ ys) : x ∈ primeCoordinates n := by
    rw [b3]
    exact Qg _ hx
  have n5 : Odd p := ho.of_dvd_nat hd
  have a3 : TailFits (p + 2) ys := by
    apply tailFits_of_sorted (by omega : 2 < p + 2) _ _ o9.2
    · intro x h
      have hq := o9.1 x h
      obtain ⟨i, hi⟩ := n5
      obtain ⟨j, hj⟩ := primeCoordinates_odd ho (hx x h)
      change p < x.1 at hq
      omega
    · intro x h
      have h' := primeCoordinates_prime_pos (hx x h)
      exact ⟨h'.1, primeCoordinates_odd ho (hx x h), h'.2⟩
  exact ⟨p, a, ys, hp, b3, ⟨a9, rfl,
    a9.factorization_pos_of_dvd ho.pos.ne' hd, by simp⟩, a3, c1⟩

/-- A bounded root at five discharges its matching support and exponent range. -/
theorem noPrimitiveWeird10Pow21_coprimeThree_of_exponentRoot {n r e : ℕ} {fixed : Bool}
    (root : (⟨[⟨5, e, fixed⟩], 7, r⟩ : Box).ClosedBelow (10 ^ 21))
    (hn : n < 10 ^ 21) (ho : Odd n) (h3 : ¬ 3 ∣ n)
    (hc : n.primeFactors.card = r + 1)
    (b2 : ∀ d ∈ n.properDivisors, d.Deficient)
    (a2 : e ≤ n.factorization 5) (h9 : fixed = true → e = n.factorization 5) :
    ¬ n.Weird := by
  intro hw
  obtain ⟨p, a, ys, hp, b3, a8, ht, c1⟩ := fangRoots_cover hn ho hw.1
  have ig : ys.length = r := by omega
  have nf : p = 5 := by
    rcases hp with rfl | h
    · have hm : (3, a) ∈ primeCoordinates n := by rw [b3]; simp
      exact (h3 (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hm).1)).elim
    · exact h
  subst p
  have g7 : number ([(5, a)] ++ ys) = n := by
    rw [← b3]
    exact primeCoordinates_prod ho.pos.ne'
  have d3 : PrimeCoordinates ([(5, a)] ++ ys) := by
    rw [← b3]
    exact ⟨λ x hx ↦ (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  have kh := (mem_primeCoordinates.mp (show (5, a) ∈ primeCoordinates n by rw [b3]; simp)).2
  have ip : Slot.Fits ⟨5, e, fixed⟩ (5, a) := by
    rw [kh]
    exact ⟨(by decide : (5 : ℕ).Prime), rfl, a2, h9⟩
  exact root [(5, a)] ys ⟨.cons ip .nil, ht, ig⟩ d3
    (g7.symm ▸ hn) (g7.symm ▸ hw) (g7.symm ▸ b2)

/-- A bounded root at five discharges the matching support coprime to three. -/
theorem noPrimitiveWeird10Pow21_coprimeThree_of_root {n r : ℕ}
    (root : (⟨[⟨5, 1, false⟩], 7, r⟩ : Box).ClosedBelow (10 ^ 21))
    (hn : n < 10 ^ 21) (ho : Odd n) (h3 : ¬ 3 ∣ n)
    (hc : n.primeFactors.card = r + 1)
    (b2 : ∀ d ∈ n.properDivisors, d.Deficient) : ¬ n.Weird := by
  intro hw
  have je := (smallOddAbundant_has_three_or_five hn ho hw.1).resolve_left h3
  have a2 := (by decide : (5 : ℕ).Prime).factorization_pos_of_dvd ho.pos.ne' je
  exact noPrimitiveWeird10Pow21_coprimeThree_of_exponentRoot root hn ho h3 hc b2 a2
    (by simp) hw

/-- Fang's two starting primes and the support window after proving the first
variant suffice for the bounded exclusion. -/
theorem noOddWeird10Pow21_of_support_and_fangRoots
    (h6 : ∀ n : ℕ, Odd n → n.Weird → 6 ≤ n.primeFactors.card)
    (h3 : ∀ r, 5 ≤ r → r ≤ 15 → (⟨[⟨3, 1, false⟩], 5, r⟩ : Box).ClosedBelow (10 ^ 21))
    (h5 : ∀ r, 6 ≤ r → r ≤ 14 → (⟨[⟨5, 1, false⟩], 7, r⟩ : Box).ClosedBelow (10 ^ 21)) :
    ∀ n < 10 ^ 21, Odd n → ¬ n.Weird := by
  intro n hn ho hw
  obtain ⟨d, v6, p0, b2⟩ := primitiveWeirdDivisor hw
  have k1 : d < 10 ^ 21 := (Qk hw.1.pos v6).trans_lt hn
  have n2 : Odd d := ho.of_dvd_nat v6
  obtain ⟨p, a, ys, hp, b3, a8, ht, c1⟩ := fangRoots_cover k1 n2 p0.1
  have d5 := h6 d n2 p0
  have gl : 5 ≤ ys.length := by omega
  have g7 : number ([(p, a)] ++ ys) = d := by
    rw [← b3]
    exact primeCoordinates_prod n2.pos.ne'
  have b5 : PrimeCoordinates ([(p, a)] ++ ys) := by
    rw [← b3]
    exact ⟨λ x hx ↦ (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise d⟩
  have hc : (⟨[⟨p, 1, false⟩], p + 2, ys.length⟩ : Box).ClosedBelow (10 ^ 21) := by
    rcases hp with rfl | rfl
    · have f7 := oddBelow10Pow21_primeFactors_card_le_sixteen k1 n2
      exact h3 ys.length gl (by omega)
    · have bv : ¬ 3 ∣ d := by
        intro h3
        obtain ⟨zs, hz, _⟩ := primeCoordinates_three n2 h3
        rw [hz] at b3
        simp at b3
      have f7 := coprimeThreeOddBelow10Pow21_primeFactors_card_le_fifteen k1 n2 bv
      have a2 := coprimeThree_oddAbundant_primeFactors_card_ge_seven n2 p0.1 bv
      exact h5 ys.length (by omega) (by omega)
  exact hc [(p, a)] ys ⟨.cons a8 .nil, ht, rfl⟩ b5
    (g7.symm ▸ k1) (g7.symm ▸ p0) (g7.symm ▸ b2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

/-- Multiplication by a new prime gives an affine equation for the excess over twice the number. -/
theorem squarefreeExcess {m q s : ℕ} (hq : q.Prime) (d4 : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (c0 : s ≤ 2 * m) :
    (∑ d ∈ (m * q).divisors, d) + (2 * m - s) * q = 2 * (m * q) + s := by
  have hc : m.Coprime q := (hq.coprime_iff_not_dvd.mpr d4).symm
  have gm : (∑ d ∈ q.divisors, d) = 1 + q := by
    rw [hq.divisors]
    simp [hq.ne_one.symm]
  have kn := congrArg (· * q) (Qd c0)
  rw [Nat.add_mul, Nat.mul_assoc] at kn
  rw [hc.sum_divisors_mul, hs, gm, Nat.mul_add, Nat.mul_one]
  omega

/-- A core subset sum may be extended by one multiple of the new prime to
represent the excess of the squarefree extension. -/
theorem squarefreePseudoperfectOfSubset {m q s h : ℕ} (hq : q.Prime) (d4 : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (c0 : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) {t : Finset ℕ} (ht : t ⊆ m.divisors)
    (gc : (∑ d ∈ t, d) + (2 * m - s + h) * q = s) :
    (m * q).Pseudoperfect := by
  have hm : 0 < m := Nat.pos_of_ne_zero (λ hm ↦ d4 (hm ▸ dvd_zero q))
  have nj : 0 < m * q := Qm hm hq.pos
  have ie : m < m * q := by simpa using Qf hq.one_lt hm
  have b3 := squarefreeExcess hq d4 hs c0
  rw [Nat.add_mul] at gc
  have b7    : t ⊆ (m * q).properDivisors := by
    intro d hd
    have c8 := (Zg.mp (ht hd)).1
    exact Nat.mem_properDivisors.mpr
      ⟨c8.trans   (Qh m q),
        (Qk hm c8).trans_lt ie⟩
  suffices x2 : ∃ u ⊆ (m * q).properDivisors, ∑ d ∈ u, d = (∑ d ∈ t, d) + h * q by
    obtain ⟨u, hu, dt⟩ := x2
    refine ⟨nj, (m * q).properDivisors \ u, Finset.sdiff_subset, ?_⟩
    have hc := QM (f := λ d : ℕ ↦ d) hu
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at b3
    omega
  rcases hh with rfl | hh
  · exact ⟨t, b7, by simp⟩
  · obtain ⟨f3, b0⟩ := Nat.mem_properDivisors.mp hh
    have d0 : h * q ∈ (m * q).properDivisors := Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right f3 q, Qx b0 hq.pos⟩
    have e5 : h * q ∉ t := λ s7 ↦
      d4 ((QV q h).trans (Zg.mp (ht s7)).1)
    refine ⟨insert (h * q) t, Zm d0 b7, ?_⟩
    rw [QF e5, QA]

/-- A certified interval of core subset sums excludes all supported prime extensions. -/
theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (d4 : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (c0 : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (a4 : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (a2 : a + (2 * m - s + h) * q ≤ s)
    (f7 : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, a5⟩ := a4 (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq d4 hs c0 hh ht (by omega)

/-- A fresh divisor extends a covered interval whenever its two translates touch. -/
theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (a4 : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (mj : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := a4 x ha hx
    exact ⟨t, ht.trans (ZN v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := a4 (x - v) (by omega) (by omega)
    refine ⟨insert v t, QX _ ht, ?_⟩
    rw [QF (λ h ↦ hv (ht h)), hs]
    omega

/-- Complementing within the divisor set reflects an interval of covered sums. -/
theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (a4 : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (o1 : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x d5 il
  obtain ⟨t, ht, hs⟩ := a4 ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have q0 := QM (f := λ d : ℕ ↦ d) ht
  omega

/-- A proper-divisor interval may be shifted by the core before adjoining the prime. -/
theorem squarefreePseudoperfectOfProperInterval {m q s h a b c : ℕ} (hq : q.Prime)
    (d4 : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (c0 : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) (hc : c = 0 ∨ c = m)
    (a4 : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (a2 : a + c + (2 * m - s + h) * q ≤ s)
    (f7 : s ≤ b + c + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  refine squarefreePseudoperfectOfInterval hq d4 hs c0 hh ?_ a2 f7
  intro x hx hy
  have hm : m ≠ 0 := λ hm ↦ d4 (hm ▸ dvd_zero q)
  obtain ⟨t, ht, a5⟩ := a4 (x - c) (by omega) (by omega)
  have b7 : t ⊆ m.divisors := λ d hd ↦
    Zg.mpr ⟨(Nat.mem_properDivisors.mp (ht hd)).1, hm⟩
  rcases hc with hz | he
  · subst c
    exact ⟨t, b7, by simpa using a5⟩
  · subst c
    have e5 : m ∉ t := λ h ↦ (ZS m) (Nat.mem_properDivisors.mp (ht h)).2
    refine ⟨insert m t, Zm (Zg.mpr ⟨dvd_rfl, hm⟩) b7, ?_⟩
    rw [QF e5, a5]
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- A jump covers every possible head prime in the skipped interval. -/
theorem close_jump_next {ss : List Slot} {p stop r : ℕ}
    (d1 : (⟨ss, stop, r + 1⟩ : Box).Closed)
    (e9    : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  intro xs ys ⟨hx, hy, c1⟩ b5 hw b1
  cases ys with
  | nil => simp at c1
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨c4, i8, hq, j1, he, ht⟩ := hy
    by_cases q7 : q < stop
    · have a8 : Slot.Fits ⟨q, 1, false⟩ (q, e) :=
        ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at b5 hw b1
      exact e9 q c4 q7 hq j1 (xs ++ [(q, e)]) ys
        ⟨Zn hx (.cons a8 .nil), ht, by simpa using c1⟩ b5 hw b1
    · exact d1 xs ((q, e) :: ys)
        ⟨hx, ⟨Zz q7, i8, hq, j1, he, ht⟩, c1⟩ b5 hw b1

theorem forall₂_append_singleton {ss : List Slot} {s : Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits (ss ++ [s]) xs) :
    ∃ as x, xs = as ++ [x] ∧ List.Forall₂ Slot.Fits ss as ∧ s.Fits x := by
  induction ss generalizing xs with
  | nil =>
    simp only [List.nil_append, List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at h
    obtain ⟨x, _, hx, rfl, rfl⟩ := h
    exact ⟨[], x, rfl, .nil, hx⟩
  | cons t ss ih =>
    simp only [List.cons_append, List.forall₂_cons_left_iff] at h
    obtain ⟨x, xs, hx, i0, rfl⟩ := h
    obtain ⟨as, y, rfl, ht, hy⟩ := ih i0
    exact ⟨x :: as, y, rfl, .cons hx ht, hy⟩

/-- When the fresh prime is small, the minimum with exponent one is already
nondeficient. A pseudoperfect certificate for that minimum closes the entire
box, including all greater exponents of the fresh or old primes. -/
theorem close_squarefree_interval
    {ss : List Slot} {q next : ℕ} {m s h a b c : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (c0 : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (a4 : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (a2 : a + c + (2 * m - s + h) * q ≤ s)
    (f7 : s ≤ b + c + (2 * m - s + h) * q)
    (b6 : (2 * m - s) * q ≤ s) :
    (⟨ss ++ [⟨q, 1, false⟩], next, 0⟩ : Box).Closed := by
  let box : Box := ⟨ss ++ [⟨q, 1, false⟩], next, 0⟩
  intro xs ys a1 b8 hw b1
  have i4 : PrimeCoordinates box.minimum :=
    minimum_valid a1.1 (primeCoordinates_left b8)
  have d3 : box.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [box, Box.minimum, Slot.minimum]
  rw [d3] at i4
  have hq : q.Prime := i4.1 (q, 1) (by simp)
  have go : q.Coprime m := by
    rw [← hm]
    apply QE.mpr
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Q0.mp hw
    have bh := (Qr.mp i4.2).2.2 y hy (q, 1) (by simp)
    rw [← pow_one q]
    exact Zl _ _ hq (i4.1 y (QC _ hy)) (Ne.symm bh.ne)
  have a5 : ∑ d ∈ m.divisors, d = s := by
    rw [← hm, ← divisorSum_eq (primeCoordinates_left i4), hs]
  have e5 : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp go
  have z9 : (m * q).Pseudoperfect := squarefreePseudoperfectOfProperInterval hq e5
    a5 c0 (hh.imp_right Nat.mem_properDivisors.mpr) hc a4 a2 f7
  have hn : number box.minimum = m * q := by
    rw [d3, number_append, hm]
    simp [number]
  have hd : 2 * number box.minimum ≤ divisorSum box.minimum := by
    rw [divisorSum_eq (d3.symm ▸ i4), hn]
    have he := squarefreeExcess hq e5 a5 c0
    omega
  exact close_at_nondeficient_minimum hd (Or.inr (Or.inl (hn.symm ▸ z9)))
    xs ys a1 b8 hw b1

/-- If a fresh factor makes the minimum nondeficient while another distinct
prime is still required, every member of the branch has a nondeficient divisor. -/
theorem close_nondeficient_squarefree_prefix {ss : List Slot} {q next r : ℕ}
    (hr : 0 < r)
    (c3      : 2 * number (ss.map Slot.minimum) * q ≤
      divisorSum (ss.map Slot.minimum) * (1 + q)) :
    (⟨ss ++ [⟨q, 1, false⟩], next, r⟩ : Box).Closed := by
  apply close_minimum_with_tail (b := ⟨ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)], next, r⟩) hr
  change 2 * number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum) ≤
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
  rw [List.map_append, number_append, divisorSum_append, ← Nat.mul_assoc]
  simpa [Slot.minimum, number, divisorSum, powerSum] using c3

def HeadRangeClosed (ss : List Slot) (r lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → q.Prime → Odd q →
    (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed

theorem headRange_join {ss : List Slot} {r lo mid hi : ℕ}
    (h₁ : HeadRangeClosed ss r lo mid) (h₂ : HeadRangeClosed ss r mid hi) :
    HeadRangeClosed ss r lo hi := by
  intro q i8 k5 hp ho
  by_cases h : q < mid
  · exact h₁ q i8 h hp ho
  · exact h₂ q (Zz h) k5 hp ho

theorem headRange_single {ss : List Slot} {r q : ℕ}
    (h : q.Prime → Odd q → (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    HeadRangeClosed ss r q (q + 1) := by
  intro p a2 f7 hp ho
  have e : p = q := by omega
  subst p
  exact h hp ho

theorem headRange_empty_of_composites {ss : List Slot} {r lo hi : ℕ}
    (h : ((List.range (hi - lo)).all (λ i ↦ decide ((lo + i).minFac ≠ lo + i))) = true) :
    HeadRangeClosed ss r lo hi := by
  intro q a2 f7 hp _
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  have fl := h (q - lo) (Za.mpr (by omega))
  rw [show lo + (q - lo) = q by omega] at fl
  exact (fl hp.minFac_eq).elim

theorem headRange_squarefree {ss : List Slot} {m s h a b c lo hi : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (c0 : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (a4 : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (d5 : s ≤ b + c + (2 * m - s + h) * lo)
    (il : a + c + (2 * m - s + h) * (hi - 1) ≤ s) :
    HeadRangeClosed ss 0 lo hi := by
  intro q i8 k5 _ _
  have hu : q ≤ hi - 1 := by omega
  have ha := Qb (2 * m - s + h) hu
  have hb := Qb (2 * m - s + h) i8
  have cc := Qc q (show 2 * m - s ≤ 2 * m - s + h by omega)
  exact close_squarefree_interval hm hs c0 hh hc a4 (by omega) (by omega) (by omega)

theorem headRange_nondeficient_prefix {ss : List Slot} {r lo hi m s : ℕ}
    (hr : 0 < r) (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (e8 : (2 * m - s) * (hi - 1) ≤ s) :
    HeadRangeClosed ss r lo hi := by
  intro q _ k5 _ _
  apply close_nondeficient_squarefree_prefix hr
  rw [hm, hs, Nat.mul_add, Nat.mul_one]
  have hq : q ≤ hi - 1 := by omega
  have h₁ := (Qb (2 * m - s) hq).trans e8
  have h₂ := Qc q (show 2 * m ≤ 2 * m - s + s by omega)
  rw [Nat.add_mul] at h₂
  omega

theorem decrement_append_left {xs ys : Coordinates} {i : ℕ} (hi : i < xs.length) :
    decrement (xs ++ ys) i = decrement xs i ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i =>
      have ez : i < xs.length := by simpa using hi
      simp [decrement, ih ez]

theorem product_after_head (ss : List Slot) (q : ℕ) :
    number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = number (ss.map Slot.minimum) * q := by
  rw [List.map_append, number_append]
  simp [number, Slot.minimum]

theorem sigma_after_head (ss : List Slot) (q : ℕ) :
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = divisorSum (ss.map Slot.minimum) * (1 + q) := by
  rw [List.map_append, divisorSum_append]
  simp [divisorSum, powerSum, Slot.minimum]

theorem headRange_decrement_nondeficient {ss : List Slot} {r lo hi i z t : ℕ}
    (ez : i < ss.length)
    (hz : number (decrement (ss.map Slot.minimum) i) = z)
    (ht : divisorSum (decrement (ss.map Slot.minimum) i) = t)
    (ka : z < number (ss.map Slot.minimum))
    (e8 : (2 * z - t) * (hi - 1) ≤ t) :
    HeadRangeClosed ss r lo hi := by
  intro q _ k5 hq _
  let b : Box := ⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩
  intro xs ys a8 b5 hw b1
  have hv : PrimeCoordinates b.minimum :=
    minimum_valid a8.1 (primeCoordinates_left b5)
  have i4 : b.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [b, Box.minimum, Slot.minimum]
  have ix : 2 * (z * q) ≤ t * (1 + q) := by
    have bo : q ≤ hi - 1 := by omega
    have h₁ := (Qb (2 * z - t) bo).trans e8
    have h₂ := Qc q (show 2 * z ≤ 2 * z - t + t by omega)
    rw [Nat.add_mul] at h₂
    rw [← Nat.mul_assoc, Nat.mul_add] 
    simp only [Nat.mul_one]
    omega
  have v7 : decrement b.minimum i = decrement (ss.map Slot.minimum) i ++ [(q, 1)] := by
    rw [i4, decrement_append_left (by simpa using ez)]
  have v6 : number (decrement b.minimum i) = z * q := by
    rw [v7, number_append, hz]
    simp [number]
  have f9 : divisorSum (decrement b.minimum i) = t * (1 + q) := by
    rw [v7, divisorSum_append, ht]
    simp [divisorSum, powerSum]
  have kk : ¬ (number (decrement b.minimum i)).Deficient := by
    rw [deficient_iff_divisorSum_lt (decrement_coordinates hv i), v6, f9]
    exact ix.not_gt
  have it : number (decrement b.minimum i) < number b.minimum := by
    rw [v6, show number b.minimum = _ from product_after_head ss q]
    exact Qx ka hq.pos
  have m7 : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact Qp (minimum_dvd a8.1) _
  have c8 := (decrement_dvd b.minimum i).trans m7
  have b0 := it.trans_le (Qk hw.1.pos m7)
  exact kk (b1 _ (Nat.mem_properDivisors.mpr ⟨c8, b0⟩))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- A jump at a fixed size cutoff closes the skipped heads and the continuation. -/
theorem closeBelow_jump_next {ss : List Slot} {B p stop r : ℕ}
    (d1 : (⟨ss, stop, r + 1⟩ : Box).ClosedBelow B)
    (e9    : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, c1⟩ b5 a7 hw b1
  cases ys with
  | nil => simp at c1
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨c4, i8, hq, j1, he, ht⟩ := hy
    by_cases q7 : q < stop
    · have a8 : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have i3 : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [i3] at b5 a7 hw b1
      exact e9 q c4 q7 hq j1 (xs ++ [(q, e)]) ys
        ⟨Zn hx (.cons a8 .nil), ht, by simpa using c1⟩ b5 a7 hw b1
    · exact d1 xs ((q, e) :: ys)
        ⟨hx, ⟨Zz q7, i8, hq, j1, he, ht⟩, c1⟩ b5 a7 hw b1

private theorem tailMinimum_pos_of_pos (p r : ℕ) (hp : 0 < p) : 0 < tailMinimum p r := by
  induction r generalizing p with
  | zero => simp [tailMinimum]
  | succ r ih =>
    rw [tailMinimum]
    exact Qm hp (ih _ (by omega))

/-- If the head of a nonempty tail is at least `stop`, then the slot minimum
multiplied by `stop` is a lower bound for the completed number. -/
theorem minimum_mul_head_le_of_matches {ss : List Slot} {xs ys : Coordinates} {stop r : ℕ}
    (a1 : (⟨ss, stop, r + 1⟩ : Box).Matches xs ys) (b5 : PrimeCoordinates (xs ++ ys)) :
    number (ss.map Slot.minimum) * stop ≤ number (xs ++ ys) := by
  obtain ⟨a8, ht, c1⟩ := a1
  have e3 : number (ss.map Slot.minimum) ≤ number xs :=
    Qk (number_pos (primeCoordinates_left b5).1) (minimum_dvd a8)
  have a3 := tailMinimum_le_number ht
  change ys.length = r + 1 at c1
  rw [c1, tailMinimum] at a3
  have x7 : stop ≤ number ys :=
    (Qo stop (tailMinimum_pos_of_pos (stop + 2) r (by omega))).trans a3
  rw [number_append]
  exact Qj e3 x7

/-- A finite head range closes the box below `B` once the slot minimum
times the first unchecked head reaches `B`. Taking `r = 0` gives the
last-prime cutoff. -/
theorem closeBelow_of_headRange_size_stop {ss : List Slot} {B p stop r : ℕ}
    (ed : HeadRangeClosed ss r p stop)
    (a7 : B ≤ number (ss.map Slot.minimum) * stop) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  apply closeBelow_jump_next (stop := stop)
  · intro xs ys a1 b5 b0 _ _
    exact b0.not_ge (a7.trans (minimum_mul_head_le_of_matches a1 b5))
  · intro q i8 k5 hq a0
    exact closedBelow_of_closed (ed q i8 k5 hq a0) B

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- A structurally recursive composite test for certificate replay. Finding
any proper factor is sufficient to omit a prime branch. -/
def hasOddFactor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d = 0 then true
    else hasOddFactor n fuel (d + 2)

theorem hasOddFactor_false_of_prime {n : ℕ} (hp : n.Prime) (fuel d : ℕ)
    (hd : 2 ≤ d) : hasOddFactor n fuel d = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [hasOddFactor]
    split
    · rfl
    · next h =>
      have b0 : d < n := by
        have h₂ := Qc d hd
        omega
      have i9 : n % d ≠ 0 := by
        intro i9
        rcases (QS hp).mp (Nat.dvd_of_mod_eq_zero i9) with h₁ | hn
        · omega
        · omega
      exact (if_neg i9).trans (ih (d + 2) (by omega))

def mayBeOddPrime (n : ℕ) : Bool := !hasOddFactor n n 3

theorem mayBeOddPrime_of_prime {n : ℕ} (hp : n.Prime) : mayBeOddPrime n = true := by
  simp [mayBeOddPrime, hasOddFactor_false_of_prime hp]

end OddWeirdSubproblems

/-! Certified dynamic lower bounds for the distinct primes in a tail. -/

namespace OddWeirdSubproblems

/-- Advance past at most `fuel` odd composite numbers. A stopped scan is
still a lower bound, whether or not its returned endpoint is prime. -/
def firstAllowedOdd (p : ℕ) : ℕ → ℕ
  | 0 => p
  | fuel + 1 => if mayBeOddPrime p then p else firstAllowedOdd (p + 2) fuel

theorem firstAllowedOdd_ge (p fuel : ℕ) : p ≤ firstAllowedOdd p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · rfl
    · exact (QQ _ _).trans (ih _)

theorem firstAllowedOdd_odd {p : ℕ} (hp : Odd p) (fuel : ℕ) : Odd (firstAllowedOdd p fuel) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hp
    · exact ih (by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩)

theorem firstAllowedOdd_le_prime {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (a9 : q.Prime) (d7 : p ≤ q) (fuel : ℕ) : firstAllowedOdd p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact d7
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact d7
    · next h =>
      have kf : p ≠ q := by
        intro he
        subst q
        exact h (mayBeOddPrime_of_prime a9)
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ih ⟨a + 1, by omega⟩ (by omega)

def tailPrimeFloor (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let q := firstAllowedOdd p 32
    q :: tailPrimeFloor (q + 2) r

theorem tailPrimeFloor_length (p r : ℕ) : (tailPrimeFloor p r).length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [tailPrimeFloor, List.length_cons, ih]

theorem tailPrimeFloor_gt_one {p : ℕ} (hp : 1 < p) (r : ℕ) :
    ∀ q ∈ tailPrimeFloor p r, 1 < q := by
  induction r generalizing p with
  | zero => simp [tailPrimeFloor]
  | succ r ih =>
    intro q hq
    rcases Q2.mp hq with rfl | hq
    · exact hp.trans_le (firstAllowedOdd_ge _ _)
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (QQ _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨a2, _, a9, a0, _, o8⟩ := ht
      have i6 := firstAllowedOdd_le_prime hp a0 a9 a2 32
      have d9 : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨i6, ih d9 (tailFits_weaken (by omega) o8)⟩

private theorem tailFits_prime_pos {p : ℕ} {xs : Coordinates} (ht : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨_, _, hq, _, he, a3⟩ := ht
    intro y hy
    rcases Q2.mp hy with rfl | hy
    · exact ⟨hq, he⟩
    · exact ih a3 y hy

theorem tailPrimeFloor_product_le {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    {r : ℕ} (hr : r ≤ xs.length) : (tailPrimeFloor p r).prod ≤ number xs := by
  exact number_ge_floor_product (tailPrimeFloor_correct hp ht _)
    (by simpa only [tailPrimeFloor_length] using hr) (tailFits_prime_pos ht)

theorem closeBelow_of_ranked_minimum_ge {b : Box} {B : ℕ} (a0 : Odd b.next)
    (hB : B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) : b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ b5 b0 _ _
  have hx := Qk (number_pos (primeCoordinates_left b5).1) (minimum_dvd hf)
  have s5 := tailPrimeFloor_product_le a0 ht hy.ge
  rw [number_append] at b0
  exact b0.not_ge (hB.trans (Qj hx s5))

def rankedUpperNum (b : Box) : ℕ :=
  (b.slots.map Slot.upperNum).prod * (tailPrimeFloor b.next b.remaining).prod

def rankedUpperDen (b : Box) : ℕ :=
  (b.slots.map Slot.upperDen).prod * ((tailPrimeFloor b.next b.remaining).map (· - 1)).prod

private theorem ranked_indices_eq {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    (ps.map limitingIndex).prod = (ps.prod : ℚ) / (((ps.map (· - 1)).prod : ℕ) : ℚ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : 1 ≤ p := (h p (by simp)).le.trans (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (λ q hq ↦ h q (by simp [hq])), ← div_mul_div_comm, limitingIndex, QW hp]
    simp

private theorem ranked_floor_den_pos {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Qm (by omega : 0 < p - 1) (ih (λ q hq ↦ h q (by simp [hq])))

theorem close_of_ranked_upper {b : Box} (b9 : 1 < b.next) (a0 : Odd b.next)
    (c2 : rankedUpperNum b ≤ 2 * rankedUpperDen b) : b.Closed := by
  intro xs ys ⟨e3, a3, c1⟩ b8 hw _
  let ps := tailPrimeFloor b.next b.remaining
  have hp : ∀ q ∈ ps, 1 < q := tailPrimeFloor_gt_one b9 _
  have k2 (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem e3 hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have s2 : 0 < rankedUpperDen b := Qm (slot_den_pos k2) (ranked_floor_den_pos hp)
  have m6 : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq k2, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast s2)]
    exact_mod_cast c2
  have av := floorIndex_upper (tailPrimeFloor_correct a0 a3 b.remaining)
    (by simpa only [tailPrimeFloor_length] using c1.le) hp
  have d7 : ((xs ++ ys).map (λ x ↦ index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (QY (slot_prod_upper e3) av (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper e3))).trans m6
  rw [coordinate_index_eq, divisorSum_eq b8, ← Nat.abundancyIndex] at d7
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge d7

end OddWeirdSubproblems

/-! Use the size cutoff to fix an exponent before testing divisor coverage. -/

namespace OddWeirdSubproblems

/-- This split need only be searched at its fixed exponent if raising
the exponent makes the minimum possible completion too large. -/
theorem closeBelow_fix_slot_of_size {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false) (a0 : Odd b.next)
    (hB : B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum *
      (tailPrimeFloor b.next b.remaining).prod)
    (e7 : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B :=
  closeBelow_split_slot hi hf e7 (closeBelow_of_ranked_minimum_ge a0 hB)

/-- Find the first open slot whose next exponent would exceed the size budget. -/
def sizeFixedSlot (B : ℕ) (b : Box) : Option (ℕ × Slot) :=
  let floor := (tailPrimeFloor b.next b.remaining).prod
  ((List.range b.slots.length).filterMap λ i ↦ b.slots[i]?.map λ s ↦ (i, s)).find?
    λ   (i, s) ↦  !s.fixed &&
      decide (B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum * floor)

theorem sizeFixedSlot_closes {B i : ℕ} {b : Box} {s : Slot}
    (h : sizeFixedSlot B b = some (i, s)) (a0 : Odd b.next)
    (e7 : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  unfold sizeFixedSlot at h
  have d0 := List.find?_some h
  have n7 := List.mem_of_find?_eq_some h
  obtain ⟨j, _, k2⟩ := List.mem_filterMap.mp n7
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp k2
  cases he
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at d0
  exact closeBelow_fix_slot_of_size hu d0.1 a0 d0.2 e7

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

/-- The additional exponent budget is measured relative to the minimum
product of all old slots and all ranked fresh prime floors. -/
def exponentBudget (B : ℕ) (b : Box) : ℕ :=
  (B - 1) / (number b.minimum * (tailPrimeFloor b.next b.remaining).prod)

private def floorSlot (p : ℕ) : Slot := ⟨p, 1, false⟩

def exponentCapSlot (R : ℕ) (s : Slot) : ℕ × ℕ :=
  (s.prime, if s.fixed then s.exponent else s.exponent + Nat.log s.prime R)

def exponentCapSlots (b : Box) : List Slot :=
  b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot

/-- Keep fixed exponents and cap each open exponent by the integer logarithm
of the leftover size budget. Fresh slots use the ranked prime floors. -/
def exponentCapCoordinates (B : ℕ) (b : Box) : Coordinates :=
  (exponentCapSlots b).map (exponentCapSlot (exponentBudget B b))

/-- The finite cap is checked with natural cross-products. -/
def exponentCapOk (B : ℕ) (b : Box) : Bool :=
  let cs := exponentCapCoordinates B b
  decide (divisorSum cs ≤ 2 * number cs)

private theorem index_succ_of_pos {p e : ℕ} (hp : 0 < p) :
    index p (e + 1) = index p e + 1 / (p : ℚ) ^ (e + 1) := by
  have a5 : powerSum p (e + 1) = p * powerSum p e + 1 := by
    simp only [powerSum_eq_sum]
    exact geom_sum_succ
  have t0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold index
  rw [a5, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, pow_succ',
    mul_div_mul_left _ _ t0]

private theorem index_mono_exponent {p : ℕ} (hp : 0 < p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  rw [index_succ_of_pos hp]
  exact le_add_of_nonneg_right (by positivity)

private theorem index_antitone_base {p q : ℕ} (hp : 0 < p) (c4 : p ≤ q) (e : ℕ) :
    index q e ≤ index p e := by
  induction e with
  | zero => simp [index, powerSum]
  | succ e ih =>
    rw [index_succ_of_pos hp, index_succ_of_pos (hp.trans_le c4)]
    have jn : (0 : ℚ) < p := by exact_mod_cast hp
    have kd : (p : ℚ) ≤ q := by exact_mod_cast c4
    exact add_le_add ih (one_div_le_one_div_of_le (Q1 jn _)
      (pow_le_pow_left₀ jn.le kd _))

def NumericalFit (s : Slot) (x : ℕ × ℕ) : Prop :=
  1 < s.prime ∧ s.prime ≤ x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

theorem index_le_of_numericalFit {s : Slot} {x : ℕ × ℕ} {e : ℕ}
    (hx : NumericalFit s x) (he : x.2 ≤ e) : index x.1 x.2 ≤ index s.prime e :=
  have hp : 0 < s.prime := Q7.trans hx.1
  (index_antitone_base hp hx.2.1 _).trans (index_mono_exponent hp he)

private theorem numericalFit_of_slotFits {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) : List.Forall₂ NumericalFit ss xs := by
  apply h.imp
  intro s x hx
  obtain ⟨hp, hq, he, h9⟩ := hx
  exact ⟨hq ▸ hp.one_lt, hq.le, he, h9⟩

private theorem numericalFit_of_rankFloor {ps : List ℕ} {xs : Coordinates} {p : ℕ}
    (hr : RankFloor ps xs) (hl : ps.length = xs.length)
    (bp : ∀ q ∈ ps, 1 < q) (ht : TailFits p xs) :
    List.Forall₂ NumericalFit (ps.map floorSlot) xs := by
  induction ps generalizing xs p with
  | nil =>
    have hx : xs = [] := Q6.mp hl.symm
    subst xs
    exact .nil
  | cons q ps ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨t, e⟩ := x
      obtain ⟨d7, a3⟩ := hr
      obtain ⟨_, _, _, _, he, o8⟩ := ht
      exact .cons ⟨bp q (by simp), d7, he, by simp [floorSlot]⟩
        (ih a3 (by simpa using hl) (λ q' bo ↦ bp q' (Qg _ bo)) o8)

private theorem numericalFit_pow_le {s : Slot} {x : ℕ × ℕ} (h : NumericalFit s x) :
    s.prime ^ s.exponent ≤ x.1 ^ x.2 :=
  (Ql                   (Q7.trans              h.1) h.2.2.1).trans
    (QU h.2.1 _)

private theorem numericalFit_minimum_pos_le {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ number (ss.map Slot.minimum) ≤ number xs := by
  induction h with
  | nil => exact ⟨Nat.one_pos, le_rfl⟩
  | @cons s x ss xs hx _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum]
    exact ⟨Qm (Q1 (Q7.trans hx.1) _) ih.1,
      Qj (numericalFit_pow_le hx) ih.2⟩

private theorem numericalFit_cap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ NumericalFit ss xs)
    (a7 : number xs < number (ss.map Slot.minimum) * (R + 1)) :
    List.Forall₂ (λ s x ↦ NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs := by
  induction h with
  | nil => exact .nil
  | @cons s x ss xs hx ht ih =>
    simp only [List.map_cons, number_cons, Slot.minimum] at a7
    have a3 := numericalFit_minimum_pos_le ht
    have hp : 0 < s.prime := Q7.trans hx.1
    have z6 : number xs < number (ss.map Slot.minimum) * (R + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := s.prime ^ s.exponent)
      rw [← Nat.mul_assoc]
      exact (Qc _ (numericalFit_pow_le hx)).trans_lt a7
    have k7     : s.prime ^ (x.2 - s.exponent) ≤ R := by
      by_contra! hh
      have e6   : (s.prime ^ s.exponent * number (ss.map Slot.minimum)) *
          s.prime ^ (x.2 - s.exponent) ≤ x.1 ^ x.2 * number xs := by
        calc
          _ = s.prime ^ x.2 * number (ss.map Slot.minimum) := by
            rw [mul_right_comm, ← ZP, QN hx.2.2.1]
          _ ≤ _ := Qj (QU hx.2.1 _) a3.2
      exact a7.not_ge ((Qb _ (Zw hh)).trans e6)
    have he : x.2 ≤ (exponentCapSlot R s).2 := by
      cases hf : s.fixed
      · have hh := Zr hx.1 k7
        simp only [exponentCapSlot, hf, Bool.false_eq_true, if_false]
        have d7 := hx.2.2.1
        omega
      · simp [exponentCapSlot, hf, hx.2.2.2 hf]
    exact .cons ⟨hx, he⟩ (ih z6)

private theorem indices_le_exponentCap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ (λ s x ↦ NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    (xs.map (λ x ↦ index x.1 x.2)).prod ≤
      ((ss.map (exponentCapSlot R)).map (λ x ↦ index x.1 x.2)).prod := by
  induction h with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    have g8 : index x.1 x.2 ≤ index (exponentCapSlot R s).1 (exponentCapSlot R s).2 :=
      index_le_of_numericalFit hx.1 hx.2
    simp only [List.map_cons, List.prod_cons]
    exact QY g8 ih (coordinate_prod_nonneg xs) (index_nonneg _ _)

theorem numericalFit_of_matches {b : Box} {xs ys : Coordinates}
    (b9 : 1 < b.next) (a0 : Odd b.next) (a1 : b.Matches xs ys) :
    List.Forall₂ NumericalFit (exponentCapSlots b) (xs ++ ys) := by
  obtain ⟨e3, ht, hl⟩ := a1
  exact Zn (numericalFit_of_slotFits e3)
    (numericalFit_of_rankFloor (tailPrimeFloor_correct a0 ht b.remaining)
      ((tailPrimeFloor_length b.next b.remaining).trans hl.symm)
      (tailPrimeFloor_gt_one b9 _) ht)

theorem exponentCapSlots_minimum_eq (b : Box) :
    number ((exponentCapSlots b).map Slot.minimum) =
      number b.minimum * (tailPrimeFloor b.next b.remaining).prod := by
  simp only [exponentCapSlots, Box.minimum, List.map_append, number_append]
  congr 1
  generalize tailPrimeFloor b.next b.remaining = ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, number_cons, List.prod_cons, Slot.minimum, floorSlot,
      pow_one, ih]

private theorem match_capped_numericalFit {b : Box} {B : ℕ} {xs ys : Coordinates}
    (b9 : 1 < b.next) (a0 : Odd b.next) (a1 : b.Matches xs ys)
    (a7 : number (xs ++ ys) < B) :
    List.Forall₂ (λ s x ↦ NumericalFit s x ∧ x.2 ≤ (exponentCapSlot (exponentBudget B b) s).2)
      (exponentCapSlots b) (xs ++ ys) := by
  let ps := tailPrimeFloor b.next b.remaining
  let ss := exponentCapSlots b
  let A := number b.minimum * ps.prod
  let R := exponentBudget B b
  have a8 : List.Forall₂ NumericalFit ss (xs ++ ys) := numericalFit_of_matches b9 a0 a1
  have fr : number (ss.map Slot.minimum) = A := exponentCapSlots_minimum_eq b
  have hA : 0 < A := fr ▸ (numericalFit_minimum_pos_le a8).1
  have jo : B - 1 < A * (R + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hA]
    exact Nat.lt_succ_self _
  have hR : number (xs ++ ys) < number (ss.map Slot.minimum) * (R + 1) := by
    rw [fr]
    omega
  exact numericalFit_cap a8 hR

/-- The abundancy index of a completion below `B` is bounded by the product
of its independently size-capped prime-power indices. -/
theorem abundancyIndex_le_exponentCap_of_matches_below {b : Box} {B : ℕ} {xs ys : Coordinates}
    (b9 : 1 < b.next) (a0 : Odd b.next) (a1 : b.Matches xs ys)
    (d3 : PrimeCoordinates (xs ++ ys)) (a7 : number (xs ++ ys) < B) :
    (number (xs ++ ys)).abundancyIndex ≤
      (divisorSum (exponentCapCoordinates B b) : ℚ) / (number (exponentCapCoordinates B b) : ℚ) := by
  have h := indices_le_exponentCap (match_capped_numericalFit b9 a0 a1 a7)
  change _ ≤ ((exponentCapCoordinates B b).map (λ x ↦ index x.1 x.2)).prod at h
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq d3, ← Nat.abundancyIndex] at h
  exact h

/-- A size-capped upper product at most two closes the box below `B`. -/
theorem closeBelow_of_exponentCap {b : Box} {B : ℕ} (b9 : 1 < b.next) (a0 : Odd b.next)
    (n3 : divisorSum (exponentCapCoordinates B b) ≤ 2 * number (exponentCapCoordinates B b)) :
    b.ClosedBelow B := by
  intro xs ys a1 d3 a7 hw _
  have h := abundancyIndex_le_exponentCap_of_matches_below b9 a0 a1 d3 a7
  let z := (number (exponentCapCoordinates B b) : ℚ)
  have hz : 0 ≤ z := by positivity
  have hh : (divisorSum (exponentCapCoordinates B b) : ℚ) ≤ 2 * z := by
    dsimp only [z]
    exact_mod_cast n3
  have d7 : (divisorSum (exponentCapCoordinates B b) : ℚ) / z ≤ 2 := by
    refine (QZ hh hz).trans ?_
    by_cases h0 : z = 0
    · simp [h0]
    · simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (h.trans d7)

theorem exponentCapOk_closes {b : Box} {B : ℕ} (b9 : 1 < b.next) (a0 : Odd b.next)
    (h : exponentCapOk B b = true) : b.ClosedBelow B :=
  closeBelow_of_exponentCap b9 a0 (Q4 h)

private def freezeSlot (R : ℕ) (s : Slot) : Slot :=
  {s with fixed := s.fixed || decide (R < s.prime)}

/-- Fix all old exponents that cannot grow below the size cutoff in one pass.
The minimum value and the count of fresh factors stay the same. -/
def freezeSizeSlots (B : ℕ) (b : Box) : Box :=
  {b with slots := b.slots.map (freezeSlot (exponentBudget B b))}

private theorem slots_fit_frozen {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (hf : List.Forall₂ Slot.Fits ss xs)
    (n3 : List.Forall₂ (λ s x ↦ NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    List.Forall₂ Slot.Fits (ss.map (freezeSlot R)) xs := by
  induction hf with
  | nil => exact .nil
  | @cons s x ss xs hs _ ih =>
    cases n3 with
    | cons hc of =>
      refine .cons ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩ (ih of)
      intro h9
      change (s.fixed || decide (R < s.prime)) = true at h9
      obtain hf | c9 := Bool.or_eq_true_iff.mp h9
      · exact hs.2.2.2 hf
      · have ev : Nat.log s.prime R = 0 := Nat.log_of_lt (Q4 c9)
        apply Nat.le_antisymm hs.2.2.1
        have jl := hc.2
        simp only [exponentCapSlot, ev, Nat.add_zero, ite_self] at jl
        exact jl

theorem freezeSizeSlots_closes {B : ℕ} {b : Box} (b9 : 1 < b.next) (a0 : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedBelow B) : b.ClosedBelow B := by
  intro xs ys a1 d3 a7 hw b2
  have e3 := List.forall₂_take b.slots.length
    (match_capped_numericalFit b9 a0 a1 a7)
  rw [a1.1.length_eq] at e3
  have hx : (exponentCapSlots b).take xs.length = b.slots := by
    rw [← a1.1.length_eq]
    simp [exponentCapSlots]
  rw [hx, List.take_left] at e3
  exact h xs ys ⟨slots_fit_frozen a1.1 e3, a1.2⟩ d3 a7 hw b2

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (e1 : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨gy, b6⟩ := Z5.mp e1
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨a2, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih b6 hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih b6 hr
      have e5 : w ∉ t := λ d0 ↦ gy (List.mem_toFinset.mp (ht d0))
      refine ⟨insert w t, by simpa using QX w ht, ?_⟩
      rw [QF e5, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (e1 : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x a2 f7
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (λ k : ℕ ↦ k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits e1 hb

/-- Verify that each next divisor touches the current interval, then extend. -/
def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (e1 : (ds ++ ws).Nodup) (a4 : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using a4
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have b3 : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [b3] at e1 ⊢
    rw [List.sum_cons, ← ZA]
    apply ih e1 _ h.2
    have e5 : w ∉ ds.toFinset := by
      intro hw
      have b6 : (ds ++ [w]).Nodup := (QB.mp e1).1
      exact (QB.mp b6).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have y9 : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [y9]
    exact subsetSumIntervalInsert e5 a4 h.1

theorem cover_of_verified_divisor_interval {n a b : ℕ} {ds ws : List ℕ}
    (e1 : (ds ++ ws).Nodup)
    (f3 : ∀ d ∈ ds ++ ws, d ∣ n ∧ d < n)
    (m5 : bitIntervalOk ds a b = true)
    (im : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  have b6 := (QB.mp e1).1
  have hc := cover_of_growIntervalOk e1 (cover_of_bitIntervalOk b6 m5) im
  intro x a2 f7
  obtain ⟨t, ht, hs⟩ := hc x a2 f7
  exact ⟨t, λ d hd ↦ Nat.mem_properDivisors.mpr (f3 d (List.mem_toFinset.mp (ht hd))), hs⟩

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (jy : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans jy, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (λ d ↦ decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, λ d hd ↦ Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_bits {n a b : ℕ} {ds : List ℕ}
    (hd : divisorListOk n ds = true) (hb : bitIntervalOk ds a b = true) :
    Covered n.properDivisors a b :=
  cover_mono (divisorListOk_sound hd).2 (cover_of_bitIntervalOk (divisorListOk_sound hd).1 hb)

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨e1, b4⟩ := divisorListOk_sound hd
  exact cover_mono b4 (cover_of_growIntervalOk e1
    (cover_of_bitIntervalOk (QB.mp e1).1 hb) hg)

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (λ x : ℕ ↦ x) h

theorem cover_reflected_bits {n a b : ℕ} {small ds : List ℕ}
    (hd : divisorListOk n ds = true) (c9 : small.toFinset ⊆ ds.toFinset)
    (hs : small.Nodup) (hb : bitIntervalOk small a b = true)
    (o1 : a ≤ b) (cf : b ≤ ds.sum) :
    Covered n.properDivisors (ds.sum - b) (ds.sum - a) := by
  obtain ⟨b6, b4⟩ := divisorListOk_sound hd
  have hc := cover_mono c9 (cover_of_bitIntervalOk hs hb)
  rw [← sum_toFinset_of_nodup b6] at cf ⊢
  exact cover_mono b4 (subsetSumIntervalReflect hc o1 cf)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def divisorsFromCoordinates : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs =>
    let ds := divisorsFromCoordinates fs
    (List.range (e + 1)).flatMap (λ i ↦ ds.map (λ d ↦ d * p ^ i))

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | fuel + 1, ds =>
    if ds.length < 2 then ds
    else
      let mid := ds.length / 2
      mergeDivisors ds.length (sortDivisors fuel (ds.take mid)) (sortDivisors fuel (ds.drop mid))

def sortedDivisors (fs : Coordinates) : List ℕ :=
  sortDivisors 30 (divisorsFromCoordinates fs)

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []

def growPrefix (a : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | b, d :: ds =>
    if a + d ≤ b + 1 then d :: growPrefix a (b + d) ds else []

def highestPresent : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits >>> mid = 0 then highestPresent fuel bits lo
    else highestPresent fuel bits mid

def effectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 10 missing 0 + 1

def bitWitness : List ℕ → ℕ → List ℕ
  | [], _ => []
  | w :: ws, x =>
    if (subsetBits ws).testBit x then bitWitness ws x
    else w :: bitWitness ws (x - w)

def peelGrowth (a : ℕ) : List ℕ → ℕ → ℕ → List ℕ × ℕ
  | [], _, x => ([], x)
  | w :: ws, b, x =>
    if b - w < x then
      let (ds, y) := peelGrowth a ws (b - w) (x - w)
      (w :: ds, y)
    else peelGrowth a ws (b - w) x

/-- Recover an actual subset from the bitset and translated central interval.
Every proposed subset is checked independently by `witnessOk`. -/
def intervalWitness (ds : List ℕ) (x : ℕ) : Option (List ℕ) :=
  let short := smallPrefix 1024 ds
  let bits := subsetBits short
  if bits.testBit x then some (bitWitness short x)
  else
    let a := effectiveLow bits short.sum
    let b := short.sum - a
    if b < a then none
    else
      let extra := growPrefix a b (ds.drop short.length)
      let high := b + extra.sum
      if a ≤ x && x ≤ high then
        let (ws, y) := peelGrowth a extra.reverse high x
        if bits.testBit y then some (ws ++ bitWitness short y) else none
      else none

def cofactorWitness (fs : Coordinates) (p i target : ℕ) : Option (List ℕ) :=
  let rest := fs.eraseIdx i
  let ds := sortedDivisors rest
  let shifts := [0, p] ++ rest.map (λ t ↦ p * t.1)
  shifts.findSome? (λ w ↦
    if w ≤ target then
      (intervalWitness ds (target - w)).map (λ chosen ↦
        if w = 0 then chosen else w :: chosen)
    else none)

def hintedWitness (fs : Coordinates) (i h target : ℕ) : Option (List ℕ) := do
  let (p, _) ← fs[i]?
  let scaled := p * h
  if target < scaled then none
  else
    let ds := sortedDivisors (fs.eraseIdx i)
    let chosen ← intervalWitness ds (target - scaled)
    pure (if scaled = 0 then chosen else scaled :: chosen)

def hintedWitnessOk (fs : Coordinates) (i h : ℕ) : Bool :=
  let n := number fs
  let s := divisorSum fs
  match hintedWitness fs i h (s - 2 * n) with
  | some ds => witnessOk n s (sortDivisors 30 ds)
  | none => false

theorem hintedWitnessOk_closes {b : Box} {i h : ℕ}
    (a6 : hintedWitnessOk b.minimum i h = true) : b.Closed := by
  unfold hintedWitnessOk at a6
  dsimp only at a6
  split at a6
  · exact witnessOk_closes a6
  · contradiction

def suggestedWitness (fs : Coordinates) (target : ℕ) : Option (List ℕ) :=
  fs.zipIdx.reverse.findSome? (λ ((p, _), i) ↦ cofactorWitness fs p i target)

def automaticWitnessOk (fs : Coordinates) : Bool :=
  let n := number fs
  let s := divisorSum fs
  match suggestedWitness fs (s - 2 * n) with
  | none => false
  | some ds => witnessOk n s (sortDivisors 30 ds)

theorem automaticWitnessOk_closes {b : Box} (h : automaticWitnessOk b.minimum = true) :
    b.Closed := by
  change (match suggestedWitness b.minimum (divisorSum b.minimum - 2 * number b.minimum) with
    | none => false
    | some ds => witnessOk (number b.minimum) (divisorSum b.minimum) (sortDivisors 30 ds)) = true at h
  split at h
  · contradiction
  · exact witnessOk_closes h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure IntervalSource where
  kind : ℕ
  low : ℕ
  high : ℕ

structure CoreCoverage where
  proper : List ℕ
  small : List ℕ
  growing : List ℕ
  seedLo : ℕ
  seedHi : ℕ
  central : List IntervalSource

def zeroRun : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits &&& (2 ^ mid - 1) = 0 then zeroRun fuel bits mid
    else zeroRun fuel bits lo

def bitRunsAux : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fuel + 1, bits, offset =>
    if bits = 0 then []
    else
      let first := zeroRun 11 bits 0
      let start := bits >>> first
      let mask := 2 ^ (1025 - (offset + first)) - 1
      let missing := mask ^^^ (start &&& mask)
      let count := if missing = 0 then 1025 - (offset + first) else zeroRun 11 missing 0
      let low := offset + first
      let next := low + count
      if count = 0 then []
      else (low, next - 1) :: bitRunsAux fuel (start >>> count) next

def bitRuns (bits size : ℕ) : List (ℕ × ℕ) :=
  bitRunsAux size (bits &&& (2 ^ size - 1)) 0 |>.map (λ (a, b) ↦ (a, min b (size - 1)))

def makeCoverage (fs : Coordinates) : CoreCoverage :=
  let proper := (sortedDivisors fs).dropLast
  let small := smallPrefix 1024 proper
  let bits := subsetBits small
  let a := effectiveLow bits small.sum
  let b := small.sum - a
  let growing := if a ≤ b then growPrefix a b (proper.drop small.length) else []
  ⟨proper, small, growing, a, b, if a ≤ b then [⟨0, a, b + growing.sum⟩] else []⟩

def IntervalSource.endpoints (c : CoreCoverage) (t : IntervalSource) : ℕ × ℕ :=
  if t.kind = 2 then (c.proper.sum - t.high, c.proper.sum - t.low)
  else (t.low, t.high)

def IntervalSource.ok (n : ℕ) (c : CoreCoverage) (t : IntervalSource) : Bool :=
  if t.kind = 0 then
    divisorListOk n (c.small ++ c.growing) &&
      bitIntervalOk c.small c.seedLo c.seedHi &&
      growIntervalOk c.seedLo c.seedHi c.growing &&
      decide (c.seedLo ≤ t.low ∧ t.high ≤ c.seedHi + c.growing.sum)
  else if t.kind = 1 then
    divisorListOk n c.small && bitIntervalOk c.small t.low t.high
  else if t.kind = 2 then
    divisorListOk n c.proper && tightlySorted c.small &&
      decide (c.small = c.proper.take c.small.length) &&
      bitIntervalOk c.small t.low t.high &&
      decide (t.low ≤ t.high ∧ t.high ≤ c.proper.sum)
  else false

theorem intervalSource_ok_covers {n : ℕ} {c : CoreCoverage} {t : IntervalSource}
    (h : t.ok n c = true) :
    Covered n.properDivisors (t.endpoints c).1 (t.endpoints c).2 := by
  unfold IntervalSource.ok at h
  by_cases h0 : t.kind = 0
  · simp only [if_pos h0, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [IntervalSource.endpoints, show t.kind ≠ 2 by omega, if_false]
    have oe := cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2
    intro x hx hy
    exact oe x (h.2.1.trans hx) (hy.trans h.2.2)
  by_cases h1 : t.kind = 1
  · simp only [if_neg h0, if_pos h1, Bool.and_eq_true] at h
    simpa only [IntervalSource.endpoints, show t.kind ≠ 2 by omega, if_false] using
      (cover_of_validated_bits h.1 h.2)
  by_cases h2 : t.kind = 2
  · simp only [if_neg h0, if_neg h1, if_pos h2, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [IntervalSource.endpoints, if_pos h2]
    apply cover_reflected_bits h.1.1.1.1 _ (tightlySorted_nodup h.1.1.1.2) h.1.2 h.2.1 h.2.2
    intro x hx
    apply List.mem_toFinset.mpr
    have n4 := List.mem_toFinset.mp hx
    rw [h.1.1.2] at n4
    exact List.mem_of_mem_take n4
  · simp [h0, h1, h2] at h

structure SweepInterval where
  source : IntervalSource
  multiple : ℕ
  shift : ℕ
  remainUntil : ℕ

def sweepIntervalOk (n s first stop : ℕ) (c : CoreCoverage) (a : SweepInterval) : Bool :=
  let (low, high) := a.source.endpoints c
  let slope := 2 * n - s + a.multiple
  a.source.ok n c &&
  decide (s ≤ 2 * n ∧ (a.multiple = 0 ∨ (a.multiple ∣ n ∧ a.multiple < n)) ∧
    (a.shift = 0 ∨ a.shift = n) ∧
    s ≤ high + a.shift + slope * first ∧ low + a.shift + slope * (stop - 1) ≤ s)

theorem sweepIntervalOk_closes {ss : List Slot} {first stop : ℕ}
    {c : CoreCoverage} {a : SweepInterval}
    (h : sweepIntervalOk (number (ss.map Slot.minimum)) (divisorSum (ss.map Slot.minimum))
      first stop c a = true) : HeadRangeClosed ss 0 first stop := by
  dsimp [sweepIntervalOk] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact headRange_squarefree rfl rfl h.2.1 h.2.2.1 h.2.2.2.1
    (intervalSource_ok_covers h.1) h.2.2.2.2.1 h.2.2.2.2.2

def bestSweepFrom (n s first stop : ℕ) (ss : List Slot)
    (c : CoreCoverage) (sources : List IntervalSource) : Option SweepInterval :=
  ([0, 1] ++ ss.map Slot.prime).foldl (λ best h ↦
    sources.foldl (λ best source ↦
      let (lo, hi) := IntervalSource.endpoints c source
      let slope := 2 * n - s + h
      [0, n].foldl (λ best shift ↦
        let endAt := min stop ((s - (lo + shift)) / slope + 1)
        if first < endAt && lo + shift ≤ s && s ≤ hi + shift + slope * first &&
          (best.map SweepInterval.remainUntil).getD first < endAt
        then some ⟨source, h, shift, endAt⟩
        else best) best) best) none

def bestSweepInterval (n s first stop : ℕ) (ss : List Slot)
    (c : CoreCoverage) : Option SweepInterval :=
  (bestSweepFrom n s first stop ss c c.central).orElse (λ _ ↦
    let runs := bitRuns (subsetBits c.small) (c.small.sum + 1)
    let sources := runs.map (λ (l, h) ↦ ⟨1, l, h⟩) ++
      runs.map (λ (l, h) ↦ ⟨2, l, h⟩)
    bestSweepFrom n s first stop ss c sources)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def minimumAutoOk (fallback : ℕ → List ℕ) (b : Box) : Bool :=
  minimumOk fallback b || automaticWitnessOk b.minimum

theorem minimumAutoOk_closes {fallback : ℕ → List ℕ} {b : Box}
    (c3 : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumAutoOk fallback b = true) : b.Closed := by
  rcases Bool.or_eq_true_iff.mp h with hm | hw
  · exact minimumOk_closes c3 hm
  · exact automaticWitnessOk_closes hw

def bestDeletionBound (ss : List Slot) (stop : ℕ) : Option (ℕ × ℕ) :=
  let fs := ss.map Slot.minimum
  (List.range ss.length).foldl (λ best i ↦
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    let d := 2 * z - t
    let jump := if d = 0 then stop else min stop (t / d + 1)
    if z < number fs && (best.map Prod.snd).getD 0 < jump then some (i, jump) else best) none

def sweepStep (fallback : ℕ → List ℕ) (ss : List Slot)
    (c : CoreCoverage) (first stop : ℕ) : Option ℕ :=
  let fs := ss.map Slot.minimum
  let n := number fs
  let s := divisorSum fs
  match bestSweepInterval n s first stop ss c with
  | some a =>
    if sweepIntervalOk n s first a.remainUntil c a then some a.remainUntil else none
  | none =>
    if first % 2 = 0 || first.minFac ≠ first then some (first + 1)
    else
      let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
      if 2 * number b.minimum ≤ divisorSum b.minimum && minimumAutoOk fallback b
      then some (first + 1)
      else none

theorem sweepStep_sound {fallback : ℕ → List ℕ} {ss : List Slot}
    {c : CoreCoverage} {first stop next : ℕ}
    (h : sweepStep fallback ss c first stop = some next) :
    HeadRangeClosed ss 0 first next := by
  unfold sweepStep at h
  dsimp only at h
  split at h
  · next a ha =>
    split at h
    · have eq := Option.some.inj h
      rw [← eq]
      exact sweepIntervalOk_closes ‹_›
    · contradiction
  · split at h
    · next hc =>
      have eq := Option.some.inj h
      rw [← eq]
      apply headRange_single
      intro hp ho
      have cc : first % 2 = 0 ∨ first.minFac ≠ first := by simpa using hc
      rcases cc with he | hn
      · obtain ⟨k, hk⟩ := ho
        omega
      · exact (hn hp.minFac_eq).elim
    · split at h
      · next hb =>
        have eq := Option.some.inj h
        rw [← eq]
        apply headRange_single
        intro _ _
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact minimumAutoOk_closes hb.1 hb.2
      · contradiction

def sweepReplay (fallback : ℕ → List ℕ) (ss : List Slot) (c : CoreCoverage)
    (stop : ℕ) : ℕ → ℕ → Bool
  | 0, first => decide (stop ≤ first)
  | fuel + 1, first =>
    if stop ≤ first then true
    else match sweepStep fallback ss c first stop with
    | none => false
    | some next => decide (first < next) && sweepReplay fallback ss c stop fuel next

theorem sweepReplay_sound {fallback : ℕ → List ℕ} {ss : List Slot}
    {c : CoreCoverage} {fuel first stop : ℕ}
    (h : sweepReplay fallback ss c stop fuel first = true) :
    HeadRangeClosed ss 0 first stop := by
  induction fuel generalizing first with
  | zero =>
    simp only [sweepReplay, decide_eq_true_eq] at h
    intro q i8 k5
    omega
  | succ fuel ih =>
    rw [sweepReplay] at h
    split at h
    · intro q i8 k5
      omega
    split at h
    · contradiction
    · next next g2 =>
      exact headRange_join (sweepStep_sound g2) (ih (Zt.mp h).2)

def closeSweepOk (fallback : ℕ → List ℕ) (ss : List Slot) (fuel first stop : ℕ) : Bool :=
  let fs := ss.map Slot.minimum
  let c := makeCoverage fs
  match bestDeletionBound ss stop with
  | some (i, jump) =>
    if first < jump then
      let ds := decrement fs i
      let z := number ds
      let t := divisorSum ds
      decide (i < ss.length ∧ z < number fs ∧ (2 * z - t) * (jump - 1) ≤ t) &&
        sweepReplay fallback ss c stop fuel jump
    else sweepReplay fallback ss c stop fuel first
  | none => sweepReplay fallback ss c stop fuel first

theorem closeSweepOk_sound {fallback : ℕ → List ℕ} {ss : List Slot}
    {fuel first stop : ℕ} (h : closeSweepOk fallback ss fuel first stop = true) :
    HeadRangeClosed ss 0 first stop := by
  unfold closeSweepOk at h
  dsimp only at h
  split at h
  · next i jump b3 =>
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact headRange_join (headRange_decrement_nondeficient h.1.1 rfl rfl h.1.2.1 h.1.2.2)
        (sweepReplay_sound h.2)
    · exact sweepReplay_sound h
  · exact sweepReplay_sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def nextThreshold (b : Box) : ℕ :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  let bound := s / (2 * n - s)
  2 * ((bound + 1) / 2) + 1

theorem nextThreshold_odd (b : Box) : Odd (nextThreshold b) :=
  ⟨_, rfl⟩

theorem threshold_odd_product_le {b : Box} {q : ℕ} (hq : Odd q)
    (b0 : q < nextThreshold b)
    (c0 : divisorSum b.minimum < 2 * number b.minimum) :
    (2 * number b.minimum - divisorSum b.minimum) * q ≤ divisorSum b.minimum := by
  let d := 2 * number b.minimum - divisorSum b.minimum
  have hd : 0 < d := Q5 c0
  let k := divisorSum b.minimum / d
  have jm : q ≤ k := by
    obtain ⟨a, ha⟩ := hq
    change q < 2 * ((k + 1) / 2) + 1 at b0
    omega
  exact (Qb d jm).trans (Nat.mul_div_le _ _)

theorem sweep_threshold_closes {ss : List Slot} {p r : ℕ} {fallback : ℕ → List ℕ}
    (c0 : divisorSum (ss.map Slot.minimum) < 2 * number (ss.map Slot.minimum))
    (c7     : r = 0 →
      let b : Box := ⟨ss, p, 1⟩
      closeSweepOk fallback ss 5000 p (nextThreshold b) = true)
    (d1 : (⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  apply close_jump_next d1
  intro q hp hq a9 ho
  cases r with
  | zero => exact closeSweepOk_sound (c7 rfl) q hp hq a9 ho
  | succ r =>
    apply close_nondeficient_squarefree_prefix (Nat.succ_pos _)
    have hu := threshold_odd_product_le ho hq c0
    have h := Qc q
      (show 2 * number (ss.map Slot.minimum) ≤
        2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
          divisorSum (ss.map Slot.minimum) by omega)
    rw [Nat.add_mul] at h
    rw [Nat.mul_add, Nat.mul_one]
    exact ZK h (Qe hu _)

def chooseWideSlot (b : Box) : Option ℕ :=
  b.slots.findIdx? (λ s ↦ !s.fixed)

def wideReplay (fallback : ℕ → List ℕ) (cut : Box → Bool) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if cut b then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumAutoOk fallback b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else if 0 < b.remaining && b.next < nextThreshold b then
      (if b.remaining = 1 then closeSweepOk fallback b.slots 5000 b.next (nextThreshold b) else true) &&
      wideReplay fallback cut fuel {b with next := nextThreshold b}
    else match (chooseWideSlot b).bind (λ i ↦ b.slots[i]?.map (λ s ↦ (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      wideReplay fallback cut fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      wideReplay fallback cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        wideReplay fallback cut fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if b.next.minFac = b.next then
          wideReplay fallback cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem wideReplay_closes {fallback : ℕ → List ℕ} {cut : Box → Bool} {fuel : ℕ} {b : Box}
    (e8 : ∀ box, cut box = true → box.Closed)
    (a2 : 1 < b.next) (a0 : Odd b.next) (h : wideReplay fallback cut fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [wideReplay] at h
  | succ fuel ih =>
    rw [wideReplay] at h
    split at h
    · exact e8 b ‹_›
    split at h
    · exact minimumAutoOk_closes ‹_› h
    next c3      =>
      split at h
      · exact close_of_upperNum_le a2 ‹_›
      split at h
      next m1     =>
        obtain ⟨hr, b9⟩ : 0 < b.remaining ∧ b.next < nextThreshold b := by simpa using m1
        obtain ⟨h₁, h₂⟩ := Zt.mp h
        rcases b with ⟨ss, p, r⟩
        cases r with
        | zero => exact (Nat.lt_irrefl 0 hr).elim
        | succ r =>
          have b6 : divisorSum (ss.map Slot.minimum) <
              2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge c3
          apply sweep_threshold_closes (fallback := fallback) b6 _ (ih (a2.trans b9) (nextThreshold_odd _) h₂)
          intro b3
          subst r
          simpa using h₁
      next =>
        split at h
        next i s hs =>
          have hi : b.slots[i]? = some s := by
            obtain ⟨j, _, hj⟩ := Qa.mp hs
            cases hg : b.slots[j]? <;> simp_all
          split at h
          · contradiction
          · have hf : s.fixed = false := by simp_all
            obtain ⟨h₁, h₂⟩ := Zt.mp h
            exact close_split_slot hi hf (ih a2 a0 h₁) (ih a2 a0 h₂)
        next =>
          rcases b with ⟨ss, p, r⟩
          cases r with
          | zero => contradiction
          | succ r =>
            obtain ⟨d1, e9⟩ := Zt.mp h
            have d9 : Odd (p + 2) := by
              obtain ⟨k, hk⟩ := a0
              exact ⟨k + 1, by dsimp at hk; omega⟩
            have f2 : 1 < p + 2 := by dsimp at a2; omega
            apply close_split_next a0 (ih f2 d9 d1)
            intro hp
            exact ih f2 d9 (by simpa only [if_pos hp.minFac_eq] using e9)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- A supplied seed and its adjoining weights certify an interval without
recomputing or sorting every proper divisor of the core. -/
structure LiteralInterval where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ
  multiple : ℕ
  shift : ℕ

def literalIntervalOk (n s first stop : ℕ) (a : LiteralInterval) : Bool :=
  let high := a.seedHigh + a.growth.sum
  let slope := 2 * n - s + a.multiple
  divisorListOk n (a.seed ++ a.growth) &&
  bitIntervalOk a.seed a.low a.seedHigh &&
  growIntervalOk a.low a.seedHigh a.growth &&
  decide (s ≤ 2 * n ∧ (a.multiple = 0 ∨ (a.multiple ∣ n ∧ a.multiple < n)) ∧
    (a.shift = 0 ∨ a.shift = n) ∧
    s ≤ high + a.shift + slope * first ∧ a.low + a.shift + slope * (stop - 1) ≤ s)

theorem literalIntervalOk_closes {ss : List Slot} {first stop : ℕ} {a : LiteralInterval}
    (h : literalIntervalOk (number (ss.map Slot.minimum)) (divisorSum (ss.map Slot.minimum))
      first stop a = true) : HeadRangeClosed ss 0 first stop := by
  simp only [literalIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact headRange_squarefree rfl rfl h.2.1 h.2.2.1 h.2.2.2.1
    (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2) h.2.2.2.2.1 h.2.2.2.2.2

inductive SweepAction where
  | nonprimitive (i stop : ℕ)
  | interval (stop : ℕ) (cert : LiteralInterval)
  | composite (stop : ℕ)
  | point (witness : List ℕ)

def SweepAction.stop (first : ℕ) : SweepAction → ℕ
  | .nonprimitive _ stop | .interval stop _ | .composite stop => stop
  | .point _ => first + 1

def sweepActionOk (ss : List Slot) (first : ℕ) : SweepAction → Bool
  | .nonprimitive i stop =>
    let fs := ss.map Slot.minimum
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    decide (i < ss.length ∧ z < number fs ∧ (2 * z - t) * (stop - 1) ≤ t)
  | .interval stop cert =>
    let fs := ss.map Slot.minimum
    literalIntervalOk (number fs) (divisorSum fs) first stop cert
  | .composite stop =>
    (List.range (stop - first)).all
      (λ j ↦ decide ((first + j) % 2 = 0) || !mayBeOddPrime (first + j))
  | .point ds =>
    let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
    decide (2 * number b.minimum ≤ divisorSum b.minimum) &&
      minimumOk (λ _ ↦ ds) b

theorem sweepActionOk_closes {ss : List Slot} {first : ℕ} {a : SweepAction}
    (h : sweepActionOk ss first a = true) : HeadRangeClosed ss 0 first (a.stop first) := by
  cases a with
  | nonprimitive i stop =>
    simp only [sweepActionOk, decide_eq_true_eq] at h
    exact headRange_decrement_nondeficient h.1 rfl rfl h.2.1 h.2.2
  | interval stop cert =>
    exact literalIntervalOk_closes h
  | composite stop =>
    simp only [sweepActionOk, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    intro q a2 f7 hp ho
    change q < stop at f7
    have w9 := h (q - first) (Za.mpr (by omega))
    rw [show first + (q - first) = q by omega] at w9
    rcases w9 with he | bu
    · obtain ⟨k, hk⟩ := ho
      omega
    · exact (Bool.false_ne_true (bu.symm.trans (mayBeOddPrime_of_prime hp))).elim
  | point ds =>
    simp only [sweepActionOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact headRange_single (λ _ _ ↦ minimumOk_closes h.1 h.2)

def literalSweepOk (ss : List Slot) (stop : ℕ) : ℕ → List SweepAction → Bool
  | first, [] => decide (stop ≤ first)
  | first, a :: acts =>
    sweepActionOk ss first a && literalSweepOk ss stop (a.stop first) acts

theorem literalSweepOk_closes {ss : List Slot} {first stop : ℕ} {acts : List SweepAction}
    (h : literalSweepOk ss stop first acts = true) : HeadRangeClosed ss 0 first stop := by
  induction acts generalizing first with
  | nil =>
    simp only [literalSweepOk, decide_eq_true_eq] at h
    intro q a2 f7
    omega
  | cons a acts ih =>
    obtain ⟨ha, ht⟩ := Zt.mp h
    exact headRange_join (sweepActionOk_closes ha) (ih ht)

structure LiteralInputs where
  point : Box → List ℕ
  sweep : Box → List SweepAction

theorem literal_threshold_closes {ss : List Slot} {p r : ℕ} {acts : List SweepAction}
    (c0 : divisorSum (ss.map Slot.minimum) < 2 * number (ss.map Slot.minimum))
    (c7     : r = 0 →
      let b : Box := ⟨ss, p, 1⟩
      literalSweepOk ss (nextThreshold b) p acts = true)
    (d1 : (⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  apply close_jump_next d1
  intro q hp hq a9 ho
  cases r with
  | zero => exact literalSweepOk_closes (c7 rfl) q hp hq a9 ho
  | succ r =>
    apply close_nondeficient_squarefree_prefix (Nat.succ_pos _)
    have hu := threshold_odd_product_le ho hq c0
    have h := Qc q
      (show 2 * number (ss.map Slot.minimum) ≤
        2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
          divisorSum (ss.map Slot.minimum) by omega)
    rw [Nat.add_mul] at h
    rw [Nat.mul_add, Nat.mul_one]
    exact ZK h (Qe hu _)

def literalReplay (inputs : LiteralInputs) (cut : Box → Bool) : ℕ → Box → Bool
  | 0, _ => false
  | fuel + 1, b =>
    if cut b then true
    else if 2 * number b.minimum ≤ divisorSum b.minimum then minimumOk (λ _ ↦ inputs.point b) b
    else if b.upperNum ≤ 2 * b.upperDen then true
    else if 0 < b.remaining && b.next < nextThreshold b then
      (if b.remaining = 1 then literalSweepOk b.slots (nextThreshold b) b.next (inputs.sweep b) else true) &&
      literalReplay inputs cut fuel {b with next := nextThreshold b}
    else match (chooseWideSlot b).bind (λ i ↦ b.slots[i]?.map (λ s ↦ (i, s))) with
    | some (i, s) =>
      if s.fixed then false else
      literalReplay inputs cut fuel {b with slots := b.slots.set i {s with fixed := true}} &&
      literalReplay inputs cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}}
    | none =>
      match b.remaining with
      | 0 => false
      | r + 1 =>
        literalReplay inputs cut fuel ⟨b.slots, b.next + 2, r + 1⟩ &&
        if mayBeOddPrime b.next then
          literalReplay inputs cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩
        else true

theorem literalReplay_closes {inputs : LiteralInputs} {cut : Box → Bool} {fuel : ℕ} {b : Box}
    (e8 : ∀ box, cut box = true → box.Closed)
    (a2 : 1 < b.next) (a0 : Odd b.next) (h : literalReplay inputs cut fuel b = true) :
    b.Closed := by
  induction fuel generalizing b with
  | zero => simp [literalReplay] at h
  | succ fuel ih =>
    rw [literalReplay] at h
    split at h
    · exact e8 b ‹_›
    split at h
    · exact minimumOk_closes ‹_› h
    next c3      =>
      split at h
      · exact close_of_upperNum_le a2 ‹_›
      split at h
      next m1     =>
        obtain ⟨hr, b9⟩ : 0 < b.remaining ∧ b.next < nextThreshold b := by simpa using m1
        obtain ⟨h₁, h₂⟩ := Zt.mp h
        rcases b with ⟨ss, p, r⟩
        cases r with
        | zero => exact (Nat.lt_irrefl 0 hr).elim
        | succ r =>
          have b6 : divisorSum (ss.map Slot.minimum) <
              2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge c3
          apply literal_threshold_closes (acts := inputs.sweep ⟨ss, p, r + 1⟩) b6 _ (ih (a2.trans b9) (nextThreshold_odd _) h₂)
          intro b3
          subst r
          simpa using h₁
      next =>
        split at h
        next i s hs =>
          have hi : b.slots[i]? = some s := by
            obtain ⟨j, _, hj⟩ := Qa.mp hs
            cases hg : b.slots[j]? <;> simp_all
          split at h
          · contradiction
          · have hf : s.fixed = false := by simp_all
            obtain ⟨h₁, h₂⟩ := Zt.mp h
            exact close_split_slot hi hf (ih a2 a0 h₁) (ih a2 a0 h₂)
        next =>
          rcases b with ⟨ss, p, r⟩
          cases r with
          | zero => contradiction
          | succ r =>
            obtain ⟨d1, e9⟩ := Zt.mp h
            have d9 : Odd (p + 2) := by
              obtain ⟨k, hk⟩ := a0
              exact ⟨k + 1, by dsimp at hk; omega⟩
            have f2 : 1 < p + 2 := by dsimp at a2; omega
            apply close_split_next a0 (ih f2 d9 d1)
            intro hp
            exact ih f2 d9 (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using e9)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- Compute only divisors that could take part in a small subset sum. -/
def divisorsAtMost : Coordinates → ℕ → List ℕ
  | [], B => if 1 ≤ B then [1] else []
  | (p, e) :: fs, B =>
    (List.range (e + 1)).flatMap (λ i ↦
      let w := p ^ i
      if w ≤ B then (divisorsAtMost fs (B / w)).map (λ d ↦ d * w)
      else [])

def cappedExponent (p cap : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => if p ^ (e + 1) ≤ cap then e + 1 else cappedExponent p cap e

def largestDivisorSearch : Coordinates → ℕ → ℕ
  | [], B => if B = 0 then 0 else 1
  | (p, e) :: fs, B =>
    if B = 0 then 0
    else if p ^ e * number fs ≤ B then p ^ e * number fs
    else if fs.isEmpty then p ^ cappedExponent p B e
    else
      let lo := cappedExponent p (B / number fs) e
      let hi := cappedExponent p B e
      (List.range (hi + 1 - lo)).foldl (λ best j ↦
        let w := p ^ (lo + j)
        max best (w * largestDivisorSearch fs (B / w))) 0

/-- Select a large divisor without forming and sorting the divisor list.
Higher primes lead the exponent search, and a whole feasible tail returns
its product immediately. The returned weights are verified by the caller. -/
def largestDivisorUpTo (fs : Coordinates) (B : ℕ) : ℕ :=
  largestDivisorSearch fs.reverse B

/-- Suggest a small witness by subtracting descending divisors until the
remainder can be represented in the short, computed bitset. -/
def greedyWitness (fs : Coordinates) (seed : List ℕ) (bits : ℕ) :
    ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, cap, target =>
    if target ≤ seed.sum && bits.testBit target then some (bitWitness seed target)
    else
      let d := largestDivisorUpTo fs (min cap target)
      if d ≤ seed.sum then none
      else
        (greedyWitness fs seed bits fuel (d - 1) (target - d)).map (d :: ·)

def sparseHintedWitness (fs : Coordinates) (slot h target : ℕ) : Option (List ℕ) := do
  let (p, _) ← fs[slot]?
  let rest := fs.eraseIdx slot
  let shift := h * p
  if target < shift then none else
    let ds := sortDivisors 20 (divisorsAtMost rest 1024)
    let seed := smallPrefix 1024 ds
    let target := target - shift
    let chosen ← greedyWitness rest seed (subsetBits seed) 64 (number rest) target
    pure (if shift = 0 then chosen else shift :: chosen)

def sparseHintedWitnessOk (fs : Coordinates) (slot h : ℕ) : Bool :=
  let n := number fs
  let s := divisorSum fs
  match sparseHintedWitness fs slot h (s - 2 * n) with
  | some ds => witnessOk n s (sortDivisors 30 ds)
  | none => false

theorem sparseHintedWitnessOk_closes {b : Box} {slot h : ℕ}
    (a6 : sparseHintedWitnessOk b.minimum slot h = true) : b.Closed := by
  unfold sparseHintedWitnessOk at a6
  dsimp only at a6
  split at a6
  · exact witnessOk_closes a6
  · contradiction

/-- Suggest only those adjoining weights needed by a specified interval
endpoint. The additional strict lower bound keeps them above the seed. -/
def sparseGrowth (fs : Coordinates) (low seedMax target : ℕ) :
    ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, hi, previous =>
    if target ≤ hi then some [] else
      let bound := hi + 1 - low
      let value := largestDivisorUpTo fs (min (number fs - 1) bound)
      if value ≤ seedMax || value ≤ previous then none
      else (sparseGrowth fs low seedMax target fuel (hi + value) value).map (value :: ·)

def sparseIntervalWitness (fs : Coordinates) (target : ℕ) : Option (List ℕ) :=
  let ds := sortDivisors 20 (divisorsAtMost fs 1024)
  let seed := smallPrefix 1024 ds
  let bits := subsetBits seed
  if target ≤ seed.sum && bits.testBit target then some (bitWitness seed target)
  else
    let low := effectiveLow bits seed.sum
    let high := seed.sum - low
    if target < low || high < low then none else do
      let growth ← sparseGrowth fs low (seed.getLast?.getD 0) target 64 high 0
      let (large, rest) := peelGrowth low growth.reverse (high + growth.sum) target
      if bits.testBit rest then some (large ++ bitWitness seed rest) else none

def sparseWitnessHint (fs : Coordinates) (slot h target : ℕ) : Option (List ℕ) := do
  let (p, _) ← fs[slot]?
  let shift := p * h
  if target < shift then none else
    let ds ← sparseIntervalWitness (fs.eraseIdx slot) (target - shift)
    pure (if shift = 0 then ds else shift :: ds)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- Recover a short interval proof using a selected shift and endpoint. The
arithmetic checker subsequently verifies every generated divisor and sum. -/
def recoverInterval (fs : Coordinates) (first h shift : ℕ) : Option LiteralInterval :=
  let n := number fs
  let s := divisorSum fs
  let d := 2 * n - s
  let candidates := sortDivisors 20 (divisorsAtMost fs (min 1024 (n - 1)))
  let seed := smallPrefix 1024 candidates
  let lo := effectiveLow (subsetBits seed) seed.sum
  let hi := seed.sum - lo
  let goal := s - (shift + (d + h) * first)
  (sparseGrowth fs lo (seed.getLast?.getD 0) goal 96 hi 0).map (λ ds ↦
    ⟨seed, ds, lo, hi, h, shift⟩)

theorem recoverInterval_closes {ss : List Slot} {first stop h shift : ℕ}
    (c7     : match recoverInterval (ss.map Slot.minimum) first h shift with
      | none => false
      | some cert => sweepActionOk ss first (.interval stop cert)) :
    HeadRangeClosed ss 0 first stop := by
  split at c7
  · contradiction
  · exact sweepActionOk_closes (by simpa using c7)

def packedIndexWitness (fs : Coordinates) (slot h : ℕ) : List ℕ :=
  let n := number fs
  let s := divisorSum fs
  (sparseHintedWitness fs slot h (s - 2 * n)).getD [] |> sortDivisors 30

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- Read a bounded base-128 natural number from a byte list. -/
def readVarNat : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ | _, [] => none
  | fuel + 1, b :: bs =>
    if b < 128 then some (b, bs)
    else (readVarNat fuel bs).map (λ (n, rest) ↦ (b % 128 + 128 * n, rest))

def readNatList : ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, rest => some ([], rest)
  | n + 1, bs => do
    let (value, tail) ← readVarNat 64 bs
    let (values, rest) ← readNatList n tail
    pure (value :: values, rest)

def readLengthPrefixed (bs : List ℕ) : Option (List ℕ × List ℕ) := do
  let (n, rest) ← readVarNat 64 bs
  readNatList n rest

def bytesFromNat : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => v % 256 :: bytesFromNat n (v / 256)

/-- Read a backward copy with the overlap semantics used by LZ compressors. -/
def copyFromBuffer : ℕ → ℕ → Array ℕ → Option (Array ℕ)
  | 0, _, buf => some buf
  | n + 1, distance, buf => do
    if distance = 0 || buf.size < distance then none else
      let byte ← buf[buf.size - distance]?
      copyFromBuffer n distance (buf.push byte)

/-- Token 0 is followed by a run of literal bytes, token 1 by a backward
distance and copy length. The checker validates the resulting mathematical
certificates regardless of how this byte stream was produced. -/
def expandTokens : ℕ → List ℕ → Array ℕ → Option (Array ℕ)
  | 0, [], buf => some buf
  | 0, _, _ => none
  | _ + 1, [], buf => some buf
  | fuel + 1, token :: rest, buf =>
    if token = 0 then do
      let (n, bytes) ← readVarNat 64 rest
      if bytes.length < n then none else
        expandTokens fuel (bytes.drop n) (buf ++ (bytes.take n).toArray)
    else if token = 1 then do
      let (distance, rest) ← readVarNat 64 rest
      let (n, tail) ← readVarNat 64 rest
      let buf ← copyFromBuffer n distance buf
      expandTokens fuel tail buf
    else none

private def readLittleBytes : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, data => some (0, data)
  | _ + 1, [] => none
  | n + 1, byte :: data => do
    let (value, rest) ← readLittleBytes n data
    pure (byte + (value <<< 8), rest)

private def copyPacked (value size distance count : ℕ) : ℕ :=
  let chunk := value >>> (8 * (size - distance))
  let wholeBytes := count - count % distance
  let whole := chunk * (((1 <<< (8 * wholeBytes)) - 1) / ((1 <<< (8 * distance)) - 1))
  let remainder := chunk % (1 <<< (8 * (count % distance)))
  whole + (remainder <<< (8 * wholeBytes))

/-- Use one packed natural for the backward-copy window. The replay checks
the values obtained from the decoder before using them as certificates. -/
def expandPackedTokens : ℕ → List ℕ → ℕ → ℕ → Option (List ℕ)
  | _, [], size, value => some (bytesFromNat size value)
  | 0, _ :: _, _, _ => none
  | fuel + 1, token :: data, size, value => do
    let (arg, rest) ← readVarNat 64 data
    if token = 0 then
      let (chunk, rest) ← readLittleBytes arg rest
      expandPackedTokens fuel rest (size + arg) (value + (chunk <<< (8 * size)))
    else if token = 1 && 0 < arg && arg ≤ size then
      let (count, rest) ← readVarNat 64 rest
      let chunk := copyPacked value size arg count
      expandPackedTokens fuel rest (size + count) (value + (chunk <<< (8 * size)))
    else none

def decodeInterval (bs : List ℕ) : Option (LiteralInterval × List ℕ) := do
  let (seed, rest) ← readLengthPrefixed bs
  let (growth, rest) ← readLengthPrefixed rest
  let (lo, rest) ← readVarNat 64 rest
  let (hi, rest) ← readVarNat 64 rest
  let (h, rest) ← readVarNat 64 rest
  let (c, rest) ← readVarNat 64 rest
  pure (⟨seed, growth, lo, hi, h, c⟩, rest)

def decodeSweepAction : List ℕ → Option (SweepAction × List ℕ)
  | [] => none
  | 0 :: rest => do
    let (i, rest) ← readVarNat 64 rest
    let (stop, rest) ← readVarNat 64 rest
    pure (.nonprimitive i stop, rest)
  | 1 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    let (cert, rest) ← decodeInterval rest
    pure (.interval stop cert, rest)
  | 2 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    pure (.composite stop, rest)
  | 3 :: rest => do
    let (ds, rest) ← readLengthPrefixed rest
    pure (.point ds, rest)
  | _ => none

def decodeSweep : ℕ → List ℕ → Option (List SweepAction × List ℕ)
  | 0, rest => some ([], rest)
  | n + 1, bs => do
    let (action, rest) ← decodeSweepAction bs
    let (actions, rest) ← decodeSweep n rest
    pure (action :: actions, rest)

def decodeWitnessRows : ℕ → ℕ → List ℕ → Option (List (ℕ × List ℕ) × List ℕ)
  | 0, _, rest => some ([], rest)
  | count + 1, previous, bs => do
    let (delta, rest) ← readVarNat 64 bs
    let value := previous + delta
    let (ds, rest) ← readLengthPrefixed rest
    let (rows, rest) ← decodeWitnessRows count value rest
    pure ((value, ds) :: rows, rest)

def decodeSweepRows :
    ℕ → ℕ → List ℕ → Option (List ((ℕ × ℕ) × List SweepAction) × List ℕ)
  | 0, _, rest => some ([], rest)
  | count + 1, previous, bs => do
    let (delta, rest) ← readVarNat 64 bs
    let value := previous + delta
    let (first, rest) ← readVarNat 64 rest
    let (size, rest) ← readVarNat 64 rest
    let (acts, rest) ← decodeSweep size rest
    let (rows, rest) ← decodeSweepRows count value rest
    pure (((value, first), acts) :: rows, rest)

/-- The typed checker receives the decoded data and verifies every rule. A
missing row gives an empty payload and can pass only when that payload itself
justifies the requested closure. -/
def unpackedInputs (raw : List ℕ) : Option LiteralInputs := do
  let (pointCount, rest) ← readVarNat 64 raw
  let (points, rest) ← decodeWitnessRows pointCount 0 rest
  let (sweepCount, rest) ← readVarNat 64 rest
  let (sweeps, []) ← decodeSweepRows sweepCount 0 rest | none
  pure ⟨λ b ↦ (points.lookup (number b.minimum)).getD [],
    λ b ↦ (sweeps.lookup (number b.minimum, b.next)).getD []⟩

def packedInputs (count value : ℕ) : Option LiteralInputs := do
  let data ← expandTokens count (bytesFromNat count value) #[]
  unpackedInputs data.toList

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- Return the largest weight at most the cap and the unexamined tail. -/
def takeLargestWeight (cap : ℕ) : List ℕ → ℕ → ℕ × List ℕ
  | [], best => (best, [])
  | d :: ds, best =>
    if d ≤ cap then takeLargestWeight cap ds d else (best, d :: ds)

def scanGrowth (low target : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, high, ds =>
    if target ≤ high then some []
    else
      let (d, rest) := takeLargestWeight (high + 1 - low) ds 0
      if d = 0 then none
      else (scanGrowth low target fuel (high + d) rest).map (d :: ·)

/-- Reuse the sorted divisor list across all growth steps of one interval.
The caller checks the resulting weights and overlap inequalities. -/
def sortedGrowth (fs : Coordinates) (low seedMax target high : ℕ) : Option (List ℕ) :=
  if target ≤ high then some [] else
    let ds := (sortedDivisors fs).dropWhile (· ≤ seedMax)
    scanGrowth low target 96 high (ds.takeWhile (· < number fs))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- Decode the factor and shift hint for a sparse point witness. -/
def decodePoint (b : Box) (data : List ℕ) : Option (List ℕ × List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  let i := tag / 8
  let j := tag % 8
  let fs := b.minimum
  let h := if j < 2 then j else ((fs.eraseIdx i)[j - 2]?.map Prod.fst).getD 0
  pure (packedIndexWitness fs i h, rest)

/-- The old rules close a minimum without using a payload when the number
is perfect, an extension is required, or a deletion is nondeficient. -/
def minimumNeedsWitness (b : Box) : Bool := !minimumOk (λ _ ↦ []) b

structure PointReplay where
  verify : Box → List ℕ → Option (List ℕ)
  sound : ∀ {b data tail}, verify b data = some tail → b.Closed

def PointReplay.ofDivisors (read : Box → List ℕ → Option (List ℕ × List ℕ)) : PointReplay where
  verify b data := do
    let (ds, tail) ← read b data
    if witnessOk (number b.minimum) (divisorSum b.minimum) ds then some tail else none
  sound := by
    intro b data tail h
    obtain ⟨⟨ds, tail'⟩, _, h⟩ := Qa.mp h
    dsimp only at h
    split at h
    · exact witnessOk_closes ‹_›
    · contradiction

def consumeMinimum (checkPoint : PointReplay) (b : Box) (data : List ℕ) : Option (List ℕ) :=
  if minimumNeedsWitness b then checkPoint.verify b data else some data

theorem consumeMinimum_closes
    {readPoint : PointReplay} {b : Box} {data tail : List ℕ}
    (b6 : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : consumeMinimum readPoint b data = some tail) : b.Closed := by
  unfold consumeMinimum minimumNeedsWitness at h
  split at h
  · exact readPoint.sound h
  · next hn =>
    have hm : minimumOk (λ _ ↦ []) b = true := by simpa using hn
    exact minimumOk_closes b6 hm

def divisorOfRank (rank : ℕ) (xs : Coordinates) : ℕ :=
  let result := xs.reverse.foldl (λ (r, value) (p, e) ↦
    (r / (e + 1), value * p ^ (r % (e + 1)))) (rank, 1)
  result.2

def rankDivisorList (fs : Coordinates) (gaps : List ℕ) : List ℕ :=
  let result := gaps.foldl (λ (previous, ds) gap ↦
    let rank := previous + gap
    (rank, divisorOfRank (rank - 1) fs :: ds)) (0, [])
  sortDivisors 20 result.2

def decodeRankDivisors (fs : Coordinates) (bs : List ℕ) :
    Option (List ℕ × List ℕ) := do
  let (ds, rest) ← readLengthPrefixed bs
  pure (rankDivisorList fs ds, rest)

def decodeStreamAction (b : Box) (first top : ℕ) (bs : List ℕ) :
    Option (SweepAction × List ℕ) := do
  let (tag, rest) ← readVarNat 64 bs
  if tag = 0 then
    let (gap, rest) ← readVarNat 64 rest
    pure (.composite (first + gap), rest)
  else if tag = 1 then
    let (ds, rest) ← decodeRankDivisors (b.minimum ++ [(first, 1)]) rest
    pure (.point ds, rest)
  else
    let selector := (tag - 2) / 2
    let useCore := selector % 2
    let j := selector / 2
    let h := if j < 2 then j else (b.slots[j - 2]?.map Slot.prime).getD 0
    let n := number b.minimum
    let s := divisorSum b.minimum
    let shift := if useCore = 0 then 0 else n
    let candidates := sortDivisors 20 (divisorsAtMost b.minimum (min 1024 (n - 1)))
    let seed := smallPrefix 1024 candidates
    let lo := effectiveLow (subsetBits seed) seed.sum
    let hi := seed.sum - lo
    let slope := 2 * n - s + h
    let stop := min top ((s - shift - lo) / slope + 1)
    if (tag - 2) % 2 = 0 then
      let goal := s - (shift + slope * first)
      let ds ← sortedGrowth b.minimum lo (seed.getLast?.getD 0) goal hi
      pure (.interval stop ⟨seed, ds, lo, hi, h, shift⟩, rest)
    else
      let (ds, rest) ← decodeRankDivisors b.minimum rest
      pure (.interval stop ⟨seed, ds, lo, hi, h, shift⟩, rest)

abbrev SweepReader := Box → ℕ → ℕ → List ℕ → Option (SweepAction × List ℕ)

structure SweepVerifier where
  run : Box → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  sound : ∀ {b first top data stop tail}, run b first top data = some (stop, tail) →
    HeadRangeClosed b.slots 0 first stop

def SweepVerifier.ofActions (reader : SweepReader) : SweepVerifier where
  run b first top data := do
    let (a, rest) ← reader b first top data
    if sweepActionOk b.slots first a then some (a.stop first, rest) else none
  sound := by
    intro b first top data stop tail h
    obtain ⟨⟨a, rest⟩, _, h⟩ := Qa.mp h
    dsimp only at h
    split at h
    · have he : a.stop first = stop := by simpa using congrArg (Option.map Prod.fst) h
      exact he ▸ sweepActionOk_closes ‹_›
    · contradiction

def consumeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, first, data => if stop ≤ first then some data else none
  | fuel + 1, first, data =>
    if stop ≤ first then none else do
      let (next, rest) ← readSweep.run b first stop data
      if first < next then
        consumeSweep readSweep b stop fuel next rest
      else none

theorem consumeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop fuel first : ℕ}
    {data tail : List ℕ} (h : consumeSweep readSweep b stop fuel first data = some tail) :
    HeadRangeClosed b.slots 0 first stop := by
  induction fuel generalizing first data with
  | zero =>
    simp only [consumeSweep] at h
    split at h
    · intro q a2 f7
      omega
    · contradiction
  | succ fuel ih =>
    simp only [consumeSweep] at h
    split at h
    · contradiction
    · next hl =>
      obtain ⟨⟨next, rest⟩, ha, h⟩ := Qa.mp h
      dsimp only at h
      split at h
      · exact headRange_join (readSweep.sound ha) (ih h)
      · contradiction

def consumeWholeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) (data : List ℕ) : Option (List ℕ) := do
  let (count, rest) ← readVarNat 64 data
  match bestDeletionBound b.slots stop with
  | some (i, jump) =>
    if b.next < jump then
      if sweepActionOk b.slots b.next (.nonprimitive i jump) then
        consumeSweep readSweep b stop count jump rest
      else none
    else consumeSweep readSweep b stop count b.next rest
  | none => consumeSweep readSweep b stop count b.next rest

theorem consumeWholeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop : ℕ} {data tail : List ℕ}
    (h : consumeWholeSweep readSweep b stop data = some tail) : HeadRangeClosed b.slots 0 b.next stop := by
  unfold consumeWholeSweep at h
  cases hd : readVarNat 64 data with
  | none => simp [hd] at h
  | some row =>
    obtain ⟨count, rest⟩ := row
    rw [hd] at h
    dsimp only at h
    split at h
    · next i jump b3 =>
      split at h
      · split at h
        · exact headRange_join (sweepActionOk_closes (a := .nonprimitive i jump) ‹_›) (consumeSweep_closes h)
        · contradiction
      · exact consumeSweep_closes h
    · exact consumeSweep_closes h

structure BranchPruning where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.Closed

def BranchPruning.none : BranchPruning where
  verify _ data := some (false, data)
  sound := by
    intro _ _ _ h
    simp at h

def streamReplay (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BranchPruning) (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, b, data =>
    if cut b then some data
    else do
      let (closed, data) ← prune.verify b data
      if closed then some data
      else if 2 * number b.minimum ≤ divisorSum b.minimum then consumeMinimum readPoint b data
      else if b.upperNum ≤ 2 * b.upperDen then some data
      else if 0 < b.remaining && b.next < nextThreshold b then
        (if b.remaining = 1 then consumeWholeSweep readSweep b (nextThreshold b) data else some data).bind
          (streamReplay readPoint readSweep prune cut fuel {b with next := nextThreshold b})
      else match (chooseWideSlot b).bind (λ i ↦ b.slots[i]?.map (λ s ↦ (i, s))) with
      | some (i, s) => do
        if s.fixed then none else
          let data ← streamReplay readPoint readSweep prune cut fuel {b with slots := b.slots.set i {s with fixed := true}} data
          streamReplay readPoint readSweep prune cut fuel {b with slots := b.slots.set i {s with exponent := s.exponent + 1}} data
      | none =>
        match b.remaining with
        | 0 => none
        | r + 1 => do
          let data ← streamReplay readPoint readSweep prune cut fuel ⟨b.slots, b.next + 2, r + 1⟩ data
          if mayBeOddPrime b.next then
            streamReplay readPoint readSweep prune cut fuel ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩ data
          else some data

theorem stream_threshold_closes {readSweep : SweepVerifier} {ss : List Slot} {p r : ℕ} {data : List ℕ}
    (c0 : divisorSum (ss.map Slot.minimum) < 2 * number (ss.map Slot.minimum))
    (c7     : r = 0 → ∃ tail,
      let b : Box := ⟨ss, p, 1⟩
      consumeWholeSweep readSweep b (nextThreshold b) data = some tail)
    (d1 : (⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  apply close_jump_next d1
  intro q hp hq a9 ho
  cases r with
  | zero =>
    obtain ⟨tail, h⟩ := c7 rfl
    exact consumeWholeSweep_closes h q hp hq a9 ho
  | succ r =>
    apply close_nondeficient_squarefree_prefix (Nat.succ_pos _)
    have hu := threshold_odd_product_le ho hq c0
    have h := Qc q
      (show 2 * number (ss.map Slot.minimum) ≤
        2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
          divisorSum (ss.map Slot.minimum) by omega)
    rw [Nat.add_mul] at h
    rw [Nat.mul_add, Nat.mul_one]
    exact ZK h (Qe hu _)

theorem streamReplay_closes
    {readPoint : PointReplay} {readSweep : SweepVerifier} {prune : BranchPruning} {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (e8 : ∀ box, cut box = true → box.Closed)
    (a2 : 1 < b.next) (a0 : Odd b.next) (h : streamReplay readPoint readSweep prune cut fuel b data = some tail) :
    b.Closed := by
  induction fuel generalizing b data tail with
  | zero => simp [streamReplay] at h
  | succ fuel ih =>
    rw [streamReplay] at h
    split at h
    · exact e8 b ‹_›
    obtain ⟨⟨closed, input⟩, n7, h⟩ := Qa.mp h
    cases closed
    · simp only [Bool.false_eq_true, if_false] at h
      split at h
      · exact consumeMinimum_closes ‹_› h
      next c3      =>
        split at h
        · exact close_of_upperNum_le a2 ‹_›
        split at h
        next m1     =>
          obtain ⟨hr, b9⟩ : 0 < b.remaining ∧ b.next < nextThreshold b := by simpa using m1
          rcases b with ⟨ss, p, r⟩
          cases r with
          | zero => exact (Nat.lt_irrefl 0 hr).elim
          | succ r =>
            have b6 : divisorSum (ss.map Slot.minimum) <
                2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge c3
            have hs : ∃ mid,
                (if r + 1 = 1 then consumeWholeSweep readSweep ⟨ss, p, r + 1⟩
                  (nextThreshold ⟨ss, p, r + 1⟩) input else some input) = some mid ∧
                streamReplay readPoint readSweep prune cut fuel ⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ mid = some tail :=
              Option.bind_eq_some_iff.mp h
            obtain ⟨mid, y4, az⟩ := hs
            apply stream_threshold_closes (readSweep := readSweep) (data := input) b6 _
              (ih (a2.trans b9) (nextThreshold_odd _) az)
            intro b3
            subst r
            exact ⟨mid, by simpa using y4⟩
        next =>
          split at h
          next i s hs =>
            have hi : b.slots[i]? = some s := by
              obtain ⟨j, _, hj⟩ := Qa.mp hs
              cases hg : b.slots[j]? <;> simp_all
            split at h
            · contradiction
            · have hf : s.fixed = false := by simp_all
              obtain ⟨mid, h₁, h₂⟩ := Qa.mp h
              exact close_split_slot hi hf (ih a2 a0 h₁) (ih a2 a0 h₂)
          next =>
            rcases b with ⟨ss, p, r⟩
            cases r with
            | zero => contradiction
            | succ r =>
              obtain ⟨mid, d1, e9⟩ := Qa.mp h
              have d9 : Odd (p + 2) := by
                obtain ⟨k, hk⟩ := a0
                exact ⟨k + 1, by dsimp at hk; omega⟩
              have f2 : 1 < p + 2 := by dsimp at a2; omega
              apply close_split_next a0 (ih f2 d9 d1)
              intro hp
              exact ih f2 d9 (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using e9)
    · exact prune.sound n7

theorem checkUnpackedBlock
    {readPoint : PointReplay} {b : Box} {cut : Box → Bool} {fuel count value : ℕ}
    (readSweep : SweepVerifier := .ofActions decodeStreamAction)
    (prune : BranchPruning := .none)
    (e8 : ∀ box, cut box = true → box.Closed) (a2 : 1 < b.next) (a0 : Odd b.next)
    (h : streamReplay readPoint readSweep prune cut fuel b (bytesFromNat count value) = some []) : b.Closed :=
  streamReplay_closes e8 a2 a0 h

def checkPacked (readPoint : PointReplay) (readSweep : SweepVerifier)
    (cut : Box → Bool) (fuel : ℕ) (b : Box) (count value : ℕ) (prune : BranchPruning := .none) : Bool :=
  match expandPackedTokens count (bytesFromNat count value) 0 0 with
  | none => false
  | some raw => match streamReplay readPoint readSweep prune cut fuel b raw with
    | some [] => true
    | _ => false

theorem checkPackedBlock
    {readPoint : PointReplay} {b : Box} {cut : Box → Bool} {fuel count value : ℕ}
    (readSweep : SweepVerifier := .ofActions decodeStreamAction)
    (prune : BranchPruning := .none)
    (e8 : ∀ box, cut box = true → box.Closed) (a2 : 1 < b.next) (a0 : Odd b.next)
    (h : checkPacked readPoint readSweep cut fuel b count value prune = true) : b.Closed := by
  unfold checkPacked at h
  split at h
  · contradiction
  · split at h
    · exact streamReplay_closes e8 a2 a0 ‹_›
    · contradiction

inductive ClosedCuts : List Box → Prop
  | nil : ClosedCuts []
  | cons {b : Box} {bs : List Box} : b.Closed → ClosedCuts bs → ClosedCuts (b :: bs)

theorem ClosedCuts.closedOfMem {cuts : List Box} (c5 : ClosedCuts cuts)
    {b : Box} (hb : b ∈ cuts) : b.Closed := by
  induction c5 with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases Q2.mp hb with rfl | hb
    · exact hd
    · exact ih hb

theorem checkPackedCuts {readPoint : PointReplay} {readSweep : SweepVerifier}
    {b : Box} {cuts : List Box} (prune : BranchPruning) (c5 : ClosedCuts cuts)
    (fuel count value : ℕ) (a2 : 1 < b.next) (a0 : Odd b.next)
    (h : checkPacked readPoint readSweep (λ q ↦ cuts.any (boxEqual q)) fuel b count value prune = true) :
    b.Closed := by
  apply checkPackedBlock (readSweep := readSweep) (prune := prune) _ a2 a0 h
  intro q hq
  obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
  have pp := (boxEqual_iff_eq q c).mp he
  subst c
  exact c5.closedOfMem hc

end OddWeirdSubproblems

/-! Replay a compressed bounded search with certified range and size pruning. -/

namespace OddWeirdSubproblems

/-- An odd endpoint past every fresh prime that can fit under the cutoff. -/
def boundedSweepEnd (B : ℕ) (b : Box) : ℕ :=
  min (nextThreshold b) (2 * (((B - 1) / number b.minimum + 1) / 2) + 1)

private theorem boundedSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier}
    (h : consumeWholeSweep readSweep b (boundedSweepEnd B b) data = some tail)
    (f4 : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  rcases b with ⟨ss, p, r⟩
  change r = 1 at hr
  subst r
  apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) f4
  intro q hq k5 hp a0
  by_cases e8 : q < boundedSweepEnd B ⟨ss, p, 1⟩
  · exact closedBelow_of_closed (consumeWholeSweep_closes h q hq e8 hp a0) B
  · intro xs ys hm hv b0 _ _
    have hy : ys = [] := Q6.mp hm.2.2
    have hx := Qk (number_pos (primeCoordinates_left hv).1) (minimum_dvd hm.1)
    have ia : 0 < number (ss.map Slot.minimum) := by
      have b8 := minimum_valid hm.1 (primeCoordinates_left hv)
      simp only [List.map_append, List.map_cons, List.map_nil] at b8
      exact number_pos (primeCoordinates_left b8).1
    have hu : (B - 1) / number (ss.map Slot.minimum) < q := by
      unfold boundedSweepEnd at e8
      change ¬ q < min (nextThreshold ⟨ss, p, 1⟩)
        (2 * (((B - 1) / number (ss.map Slot.minimum) + 1) / 2) + 1) at e8
      omega
    have a7 := Nat.lt_mul_of_div_lt hu ia
    rw [Nat.mul_comm] at a7
    dsimp only at hx
    rw [List.map_append] at hx
    change number (ss.map Slot.minimum ++ [(q, 1)]) ≤ number xs at hx
    rw [number_append, number_cons] at hx
    simp only [pow_one, show number [] = 1 from rfl, mul_one] at hx
    simp only [hy, Z6] at b0
    omega

private theorem thresholdSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier} {limited : Bool}
    (h : consumeWholeSweep readSweep b
      (if limited then boundedSweepEnd B b else nextThreshold b) data = some tail)
    (f4 : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  cases limited
  · rcases b with ⟨ss, p, r⟩
    change r = 1 at hr
    subst r
    apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) f4
    intro q hq k5 hp a0
    exact closedBelow_of_closed (consumeWholeSweep_closes h q hq k5 hp a0) B
  · exact boundedSweep_closes h f4 hr

/-- The ranked floor proves the search always moves past skipped composite
heads, even when the scan exhausts its rotation budget. -/
private theorem closeBelow_skip_composites {ss : List Slot} {B p r fuel : ℕ}
    (a0 : Odd p) (h : (⟨ss, firstAllowedOdd p fuel, r + 1⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B :=
  closeBelow_jump_next h λ _ a2 f7 hp hq ↦
    (f7.not_ge (firstAllowedOdd_le_prime a0 hq hp a2 fuel)).elim

private def normalizeSlots (fast : Bool) (B : ℕ) (b : Box) : Box :=
  if fast then freezeSizeSlots B b else b

private theorem normalizeSlots_closedBelow {B : ℕ} {b : Box} (fast : Bool)
    (a2 : 1 < b.next) (a0 : Odd b.next)
    (h : (normalizeSlots fast B b).ClosedBelow B) : b.ClosedBelow B := by
  cases fast
  · exact h
  · exact freezeSizeSlots_closes a2 a0 h

private def raiseAfterOddExclusion (b : Box) (i : ℕ) (s : Slot) : Box :=
  let step := if Even s.exponent then 2 else 1
  {b with slots := b.slots.set i {s with exponent := s.exponent + step}}

/-- A verified split may skip the odd exponents at one existing slot. -/
structure OddSplitReplay where
  verify : Box → List ℕ → Option (Option (ℕ × Slot) × List ℕ)
  sound : ∀ {b data i s rest B}, verify b data = some (some (i, s), rest) →
    (Even s.exponent → ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) →
    (raiseAfterOddExclusion b i s).ClosedBelow B → b.ClosedBelow B

def OddSplitReplay.none : OddSplitReplay where
  verify _ data := some (Option.none, data)
  sound := by
    intro _ _ _ _ _ _ h
    simp at h

/-- A branch certificate whose soundness may use the current cutoff. -/
structure BoundedBranchPruning (B : ℕ) where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.ClosedBelow B

def BranchPruning.bounded (prune : BranchPruning) (B : ℕ) : BoundedBranchPruning B where
  verify := prune.verify
  sound h := closedBelow_of_closed (prune.sound h) B

/-- Verify a complete subtree. Size checks, terminal ranges and optional
branch certificates use the supplied cutoff when size pruning is enabled. -/
def replayWithSizeLimit (limited fast : Bool) (B : ℕ) (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BoundedBranchPruning B) (oddSplit : OddSplitReplay)
    (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, b, data =>
    if cut b then some data
    else if limited && decide (B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) then some data
    else if (limited && fast) && exponentCapOk B b then some data
    else
      let b := normalizeSlots (limited && fast) B b
      match (if !limited || fast then none else sizeFixedSlot B b) with
      | some (i, s) =>
        replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
          {b with slots := b.slots.set i {s with fixed := true}} data
      | none =>
        if rankedUpperNum b ≤ 2 * rankedUpperDen b then some data
        else do
          let (closed, data) ← prune.verify b data
          if closed then some data
          else do
            let (split, data) ← oddSplit.verify b data
            match split with
            | some (i, s) => do
              let data ← (if Even s.exponent then
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                else some data)
              replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                (raiseAfterOddExclusion b i s) data
            | none =>
              if 2 * number b.minimum ≤ divisorSum b.minimum then consumeMinimum readPoint b data
              else if 0 < b.remaining && b.next < nextThreshold b then
                (if b.remaining = 1 then consumeWholeSweep readSweep b
                    (if limited then boundedSweepEnd B b else nextThreshold b) data
                  else some data).bind
                  (replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel {b with next := nextThreshold b})
              else match (chooseWideSlot b).bind (λ i ↦ b.slots[i]?.map (λ s ↦ (i, s))) with
              | some (i, s) => do
                if s.fixed then none else
                  let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with exponent := s.exponent + 1}} data
              | none =>
                match b.remaining with
                | 0 => none
                | r + 1 =>
                  let q := firstAllowedOdd b.next 32
                  if b.next < q then
                    replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel ⟨b.slots, q, r + 1⟩ data
                  else do
                    let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                      ⟨b.slots, b.next + 2, r + 1⟩ data
                    if mayBeOddPrime b.next then
                      replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                        ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩ data
                    else some data

theorem replayWithSizeLimit_closes
    {limited fast : Bool} {B : ℕ} {readPoint : PointReplay} {readSweep : SweepVerifier}
    {prune : BoundedBranchPruning B}
    {oddSplit : OddSplitReplay} {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (e8 : ∀ box, cut box = true → box.ClosedBelow B)
    (a2 : 1 < b.next) (a0 : Odd b.next)
    (h : replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel b data = some tail) :
    b.ClosedBelow B := by
  induction fuel generalizing b data tail with
  | zero => contradiction
  | succ fuel ih =>
    rw [replayWithSizeLimit] at h
    split at h
    · exact e8 b ‹_›
    split at h
    · exact closeBelow_of_ranked_minimum_ge a0 (Q4 (Zt.mp ‹_›).2)
    split at h
    · exact exponentCapOk_closes a2 a0 ((Zt.mp ‹_›).2)
    apply normalizeSlots_closedBelow (limited && fast) a2 a0
    have f2 : 1 < (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using a2
    have d9 : Odd (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using a0
    dsimp only at h
    generalize fk : normalizeSlots (limited && fast) B b = normalized at h ⊢
    rw [fk] at f2 d9
    clear a2 a0
    rename_i ja iz jb
    clear ja iz jb fk b
    have a2 := f2
    have a0 := d9
    clear f2 d9
    split at h
    · next i s a7 =>
      have u4 : sizeFixedSlot B normalized = some (i, s) := by cases limited <;> cases fast <;> simp_all
      exact sizeFixedSlot_closes u4 a0 (ih a2 a0 h)
    · split at h
      · exact closedBelow_of_closed (close_of_ranked_upper a2 a0 ‹_›) B
      obtain ⟨⟨closed, input⟩, n7, h⟩ := Qa.mp h
      cases closed
      · simp only [Bool.false_eq_true, if_false] at h
        obtain ⟨⟨split, rest⟩, i3, h⟩ := Qa.mp h
        cases split with
        | some row =>
          obtain ⟨i, s⟩ := row
          dsimp only at h
          obtain ⟨mid, e7, q6⟩ := Qa.mp h
          apply oddSplit.sound i3 _ (ih a2 a0 q6)
          intro t5
          rw [if_pos t5] at e7
          exact ih a2 a0 e7
        | none =>
          dsimp only at h
          split at h
          · exact closedBelow_of_closed (consumeMinimum_closes ‹_› h) B
          next c3      =>
            split at h
            next m1     =>
              obtain ⟨hr, b9⟩ : 0 < normalized.remaining ∧ normalized.next < nextThreshold normalized := by simpa using m1
              obtain ⟨mid, y4, az⟩ := Qa.mp h
              have d1 := ih (a2.trans b9) (nextThreshold_odd _) az
              rcases normalized with ⟨ss, p, r⟩
              cases r with
              | zero => exact (Nat.lt_irrefl 0 hr).elim
              | succ r =>
                cases r with
                | zero => exact thresholdSweep_closes (limited := limited) (by simpa using y4) d1 rfl
                | succ r =>
                  apply closeBelow_jump_next d1
                  intro q _ hq _ ho
                  apply closedBelow_of_closed _ B
                  apply close_nondeficient_squarefree_prefix (by omega)
                  have b6 : divisorSum (ss.map Slot.minimum) <
                      2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge c3
                  have hu := threshold_odd_product_le ho hq b6
                  have b7    := Qc q
                    (show 2 * number (ss.map Slot.minimum) ≤
                      2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
                        divisorSum (ss.map Slot.minimum) by omega)
                  rw [Nat.add_mul] at b7
                  rw [Nat.mul_add, Nat.mul_one]
                  exact ZK b7 (Qe hu _)
            next =>
              split at h
              next i s hs =>
                have hi : normalized.slots[i]? = some s := by
                  obtain ⟨j, _, hj⟩ := Qa.mp hs
                  cases hg : normalized.slots[j]? <;> simp_all
                split at h
                · contradiction
                · have hf : s.fixed = false := by simp_all
                  obtain ⟨mid, h₁, h₂⟩ := Qa.mp h
                  exact closeBelow_split_slot hi hf (ih a2 a0 h₁) (ih a2 a0 h₂)
              next =>
                rcases normalized with ⟨ss, p, r⟩
                cases r with
                | zero => contradiction
                | succ r =>
                  dsimp only at h
                  split at h
                  · exact closeBelow_skip_composites a0
                      (ih (a2.trans_le (firstAllowedOdd_ge _ _)) (firstAllowedOdd_odd a0 _) h)
                  · obtain ⟨mid, d1, e9⟩ := Qa.mp h
                    have d9 : Odd (p + 2) := by
                      obtain ⟨k, hk⟩ := a0
                      exact ⟨k + 1, by dsimp at hk; omega⟩
                    have f2 : 1 < p + 2 := by dsimp at a2; omega
                    apply closeBelow_split_next a0 (ih f2 d9 d1)
                    intro hp
                    exact ih f2 d9 (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using e9)
      · exact prune.sound n7

def boundedStreamWith (fast : Bool) (B : ℕ) (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BranchPruning) (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ) :=
  replayWithSizeLimit true fast B readPoint readSweep (prune.bounded B) .none cut

theorem boundedStreamWith_closes
    {fast : Bool} {B : ℕ} {readPoint : PointReplay} {readSweep : SweepVerifier} {prune : BranchPruning}
    {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (e8 : ∀ box, cut box = true → box.ClosedBelow B)
    (a2 : 1 < b.next) (a0 : Odd b.next)
    (h : boundedStreamWith fast B readPoint readSweep prune cut fuel b data = some tail) :
    b.ClosedBelow B :=
  replayWithSizeLimit_closes e8 a2 a0 h

private theorem unboundedReplay_independent_of_bound
    (B : ℕ) (readPoint : PointReplay) (readSweep : SweepVerifier) (prune : BranchPruning)
    (cut : Box → Bool) (fuel : ℕ) (b : Box) (data : List ℕ) :
    replayWithSizeLimit false true 0 readPoint readSweep (prune.bounded 0) .none cut fuel b data =
      replayWithSizeLimit false true B readPoint readSweep (prune.bounded B) .none cut fuel b data := by
  induction fuel generalizing b data with
  | zero => rfl
  | succ fuel ih =>
    simp only [BranchPruning.bounded] at ih
    simp only [replayWithSizeLimit, Bool.false_and, Bool.false_eq_true, if_false,
      normalizeSlots, BranchPruning.bounded, Bool.not_false, Bool.true_or, if_true, ih]

def unboundedRankedStream (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BranchPruning) (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ) :=
  replayWithSizeLimit false true 0 readPoint readSweep (prune.bounded 0) .none cut

theorem unboundedRankedStream_closes
    {readPoint : PointReplay} {readSweep : SweepVerifier} {prune : BranchPruning}
    {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (e8 : ∀ box, cut box = true → box.Closed)
    (a2 : 1 < b.next) (a0 : Odd b.next)
    (h : unboundedRankedStream readPoint readSweep prune cut fuel b data = some tail) :
    b.Closed := by
  intro xs ys hm hv hw hp
  let B := number (xs ++ ys) + 1
  change replayWithSizeLimit false true 0 readPoint readSweep (prune.bounded 0) .none cut fuel b data = some tail at h
  rw [unboundedReplay_independent_of_bound B] at h
  exact replayWithSizeLimit_closes (λ box hc ↦ closedBelow_of_closed (e8 box hc) B)
    a2 a0 h xs ys hm hv (Nat.lt_succ_self _) hw hp

def boundedStream (B : ℕ) (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BranchPruning) (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ) :=
  boundedStreamWith false B readPoint readSweep prune cut

theorem boundedStream_closes
    {B : ℕ} {readPoint : PointReplay} {readSweep : SweepVerifier} {prune : BranchPruning}
    {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (e8 : ∀ box, cut box = true → box.ClosedBelow B)
    (a2 : 1 < b.next) (a0 : Odd b.next)
    (h : boundedStream B readPoint readSweep prune cut fuel b data = some tail) :
    b.ClosedBelow B :=
  boundedStreamWith_closes e8 a2 a0 h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

/-- Each weight is at most `G` plus the sum of the preceding weights. -/
def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Qb v hd, by simpa only [Nat.mul_add] using ih hs⟩

private theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (d8 : PrefixGapBound G ws) (g9 : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, a3⟩ := d8
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih a3 (by omega)

/-- Append fresh weights in order to a covered central interval. The budget
allows each weight to exceed its preceding weights' sum by at most `G`. -/
theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (a4 : Covered D C (T - C)) (b6 : ws.Nodup) (d4 : Disjoint D ws.toFinset)
    (d8 : PrefixGapBound G ws) (g9 : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have e1 : (D.toList ++ ws).Nodup := by
    apply QB.mpr
    refine ⟨Finset.nodup_toList _, b6, ?_⟩
    intro d hd d' n6 h
    subst d'
    exact (Q3.mp d4) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr n6)
  have hg := cover_of_growIntervalOk e1 (by simpa using a4)
    (growIntervalOk_of_prefixGapBound d8 g9)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (i1 : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr i1).symm.pow_right b).sum_divisors_mul,
    Qv hp]

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (i1 : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let a5 := sumDivisors_coprime_prime_power hp i1
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [a5, a5, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    Q8 (∑ d ∈ u.properDivisors, d)] at h
  omega

/-- Raise the exponent of `p` by appending the scaled proper divisors of `u`,
then the old full number `m`. The two budget tests express the first interval
lift with additive inequalities over naturals. -/
theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (i1 : ¬ p ∣ u) (b6 : ds.Nodup)
    (f9 : ds.toFinset = u.properDivisors) (d8 : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U a4 h8 m4
  let ws := ds.map (v * ·)
  have hv : 0 < v := Q1 hp.pos _
  have hm : 0 < m := Qm hu (Q1 hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have m9 : ¬ v ∣ m := by
    intro s6
    apply i1
    apply (Ze (Q1 hp.pos a)).mp
    simpa only [v, m, pow_succ, Q8 p, Q8 u] using s6
  have p2 {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, b3⟩ := Q0.mp (List.mem_toFinset.mp hd)
    exact ⟨e, f9 ▸ List.mem_toFinset.mpr he, b3.symm⟩
  have d4 : Disjoint m.properDivisors ws.toFinset := by
    apply Q3.mpr
    intro d hd n6
    obtain ⟨e, _, rfl⟩ := p2 n6
    exact m9 ((Qh v e).trans (Nat.mem_properDivisors.mp hd).1)
  have dn : ws.Nodup := b6.map (mul_right_injective₀ hv.ne')
  have a5 : ws.sum = v * U := by
    unfold U
    rw [← f9, sum_toFinset_of_nodup b6]
    simpa only [List.map_id, ws, id_eq] using ZH ds id v
  have hc := cover_of_fresh_prefixGapBound a4 dn d4 (d8.scale v) h8
  rw [a5] at hc
  have e5 : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Zj.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := p2 h
      exact m9 ⟨e, he⟩
  have ib := subsetSumIntervalInsert e5 hc (by omega : C + m ≤ T + v * U - C + 1)
  have b4   : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have v2 : m < n := by
      rw [hn]
      simpa only [mul_one] using Qf hp.one_lt hm
    have q9 : m ∣ n := hn ▸ Qh m p
    intro d hd
    rcases QH.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨q9, v2⟩
    rcases Zj.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans q9, (Nat.mem_properDivisors.mp hd).2.trans v2⟩
    · obtain ⟨e, he, rfl⟩ := p2 hd
      obtain ⟨c8, b0⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [Q8 u v]
      exact Nat.mem_properDivisors.mpr ⟨Zy v c8, Qf b0 hv⟩
  have q0 : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp i1
  rw [q0, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono b4 ib

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (i1 : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp i1 (a + 1), sumDivisors_coprime_prime_power hp i1 a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

/-- If the first interval lift succeeds with a positive lower endpoint, the
same ordered cofactor divisors and budget tests certify all higher exponents. -/
theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (i1 : ¬ p ∣ u) (hC : 0 < C) (b6 : ds.Nodup)
    (f9 : ds.toFinset = u.properDivisors) (d8 : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U a4 h8 m4 j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have o4 {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Qb p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Qs (2 * C - 1) hp.pos
    omega
  have g2 (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp i1
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp i1 b6 f9 d8 hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (o4 hs).trans (Qe hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := o4 hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Qe (Qe hS _) 1)
  have bc (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨a4, h8, m4⟩
    | succ i ih => exact g2 (a + i) ih.1 ih.2.1 ih.2.2
  exact (bc j).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

/-- Each proper divisor is at most `g` plus the sum of the smaller proper divisors. -/
def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

/-- Multiplying by any prime propagates the proper-divisor gap bound,
including when the prime already divides the core. -/
theorem GapUpTo.mul_prime {u q g : ℕ} (hg : GapUpTo u g) (hu : 0 < u) (hq : q.Prime) :
    GapUpTo (u * q) (max (q * g) (2 * u - ∑ d ∈ u.divisors, d)) := by
  let G := max (q * g) (2 * u - ∑ d ∈ u.divisors, d)
  have d7 : q * g ≤ G := le_max_left _ _
  have aq : u < u * q := by
    simpa only [mul_one] using Qf hq.one_lt hu
  have b4 : u.properDivisors ⊆ (u * q).properDivisors := by
    intro d hd
    obtain ⟨c8, b0⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨c8.trans (Qh u q), b0.trans aq⟩
  have a5 (d : ℕ) : (∑ x ∈ u.properDivisors.filter (· < d), x) ≤
      ∑ x ∈ (u * q).properDivisors.filter (· < d), x := by
    apply Qq
    intro x hx
    obtain ⟨hx, b0⟩ := QI.mp hx
    exact QI.mpr ⟨b4 hx, b0⟩
  intro d hd
  obtain ⟨c8, k1⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul c8
  rcases (QS hq).mp hb with hb | hb
  · subst b
    simp only [mul_one]
    have om := Qk hu ha
    by_cases h : a = u
    · subst a
      have hB : 2 * u - ∑ d ∈ u.divisors, d ≤ G := le_max_right _ _
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hB
      have gh : u.properDivisors.filter (· < u) = u.properDivisors :=
        Finset.filter_true_of_mem λ d hd ↦ (Nat.mem_properDivisors.mp hd).2
      have hs := a5 u
      rw [gh] at hs
      omega
    · have fm : a ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨ha, lt_of_le_of_ne om h⟩
      exact (hg a fm).trans (Nat.add_le_add ((Qs g hq.pos).trans d7) (a5 a))
  · subst b
    have fm : a ∈ u.properDivisors := Nat.mem_properDivisors.mpr
      ⟨ha, (Nat.mul_lt_mul_right hq.pos).mp k1⟩
    rw [Q8 a q]
    have h8 : (u.properDivisors.filter (· < a)).image (q * ·) ⊆
        (u * q).properDivisors.filter (· < q * a) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Z1.mp hx
      obtain ⟨hy, kb⟩ := QI.mp hy
      obtain ⟨dl, md⟩ := Nat.mem_properDivisors.mp hy
      refine QI.mpr ⟨?_, Qf kb hq.pos⟩
      rw [Q8 u q]
      exact Nat.mem_properDivisors.mpr ⟨Zy q dl, Qf md hq.pos⟩
    have q4 := Qq (f := λ x : ℕ ↦ x) h8
    rw [Finset.sum_image (λ _ _ _ _ h ↦ mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at q4
    exact (Qb q (hg a fm)).trans (by
      rw [Nat.mul_add]
      exact Nat.add_le_add d7 q4)

private theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (b6 : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (λ x ↦ decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (b6.filter (λ x ↦ decide (x < d))), List.toFinset_filter]
  simp

private theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (λ x ↦ decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨c9, a3⟩ := Qw.mp hs.pairwise
    refine ⟨?_, ih a3.sortedLT ?_⟩
    · have y2 : ds.filter (λ d ↦ decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (c9 d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, y2] using hw
    · intro d hd
      have hh := hg d (Qg _ hd)
      simpa [List.filter_cons, c9 d hd, ZA] using hh

/-- Sorting the proper divisors gives a duplicate-free increasing list
whose prefix gap is bounded by `g`. -/
theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d d0
  rw [← sum_filtered_toFinset_eq_listSum (QD _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr d0)

private theorem le_gap_add_sum_smaller_of_prefixGapBound {ds : List ℕ} {g d : ℕ}
    (hg : PrefixGapBound g ds) (hd : d ∈ ds) :
    d ≤ g + (ds.filter (λ x ↦ decide (x < d))).sum := by
  induction ds generalizing g with
  | nil => simp at hd
  | cons w ds ih =>
    rcases hg with ⟨hw, a3⟩
    by_cases h : w < d
    · have d0 : d ∈ ds := (Q2.mp hd).resolve_left (by omega)
      simpa [List.filter_cons, h, ZA] using ih a3 d0
    · exact ((Zz h).trans hw).trans (QQ _ _)

/-- A gap certificate in any order, including prime-power layers, bounds
the gap after sorting the same proper divisors. -/
theorem PrefixGapBound.gapUpTo {ds : List ℕ} {n g : ℕ} (hg : PrefixGapBound g ds)
    (b6 : ds.Nodup) (f9 : ds.toFinset = n.properDivisors) : GapUpTo n g := by
  intro d hd
  rw [← f9, sum_filtered_toFinset_eq_listSum b6]
  exact le_gap_add_sum_smaller_of_prefixGapBound hg (List.mem_toFinset.mp (f9.symm ▸ hd))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (b4 : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans b4, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (g1 : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (d5 : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! d8
  have px : d ≤ T := single_le_sum (f := λ x : ℕ ↦ x) (λ _ _ ↦ ZL _) hd
  have qa : 2 * C ≤ T := hC
  have pg : S + G < d := by omega
  obtain ⟨x, hx, n4, t, b4, a5⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases dy : S + 1 + G ≤ C
      · obtain ⟨x, hx, n4, hp⟩ := d5 (S + 1) dy
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := g1 C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := g1 (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, mb, t, ht, hs⟩ := d5 j hj
        have o8 := QM (f := λ v : ℕ ↦ v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at o8
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at mb
          omega
        · dsimp [j] at hz
          omega
        · omega
  have c9 : t ⊆ D.filter (· < d) := by
    intro v hv
    refine QI.mpr ⟨b4 hv, ?_⟩
    have d7 : v ≤ ∑ k ∈ t, k := single_le_sum (f := λ k : ℕ ↦ k) (λ _ _ ↦ ZL _) hv
    omega
  have d7 : (∑ v ∈ t, v) ≤ S := Qq c9
  omega

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range (C + 1 - G)).all (λ j ↦
    (List.range G).any (λ i ↦ bits.testBit (j + i)))

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨i, hi, m5⟩ := h j (by omega)
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn m5⟩

def lowModulusOk (ds : List ℕ) (C M : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range C).all (λ i ↦ !(decide (M ∣ i)) || bits.testBit i)

theorem lowModulusOk_sound {ds : List ℕ} {C M : ℕ} (hn : ds.Nodup)
    (h : lowModulusOk ds C M = true) : ∀ i < C, M ∣ i → HasSubsetSum ds.toFinset i := by
  intro i hi hd
  simp only [lowModulusOk, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact testBit_subsetBits hn ((h i hi).resolve_left λ w9 ↦ w9 hd)

theorem pseudoperfect_of_central_and_modulus {n C M : ℕ}
    (hA : n.Abundant) (hc : C ≤ n)
    (a4 : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (c9 : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x)
    (hm : M ∣ 2 * n) (hs : M ∣ ∑ d ∈ n.divisors, d) : n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have ha : n < T := hA
  have b3 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at b3
  have c8 : M ∣ excess := by
    have hd := Z2 hs hm
    rwa [b3, show T + n - 2 * n = excess by dsimp [excess]; omega] at hd
  have ap : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < C
    · exact c9 excess h c8
    · exact a4 excess (by omega) (by dsimp [excess]; omega : excess ≤ T - C)
  obtain ⟨t, ht, a5⟩ := ap
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have k3 := QM (f := λ v : ℕ ↦ v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at k3
  dsimp [excess] at a5
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

/-- Append fresh weights in increasing order. The sum of the fresh weights
smaller than `d` is the extra budget available when inserting `d`. -/
theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (a4 : Covered D C (T - C)) (fg : Disjoint D E)
    (g2 : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using a4
  | insert d E b0 ih =>
    have b6 : d ∉ E := λ hd ↦ (ZS d) (b0 d hd)
    have x0 (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (fg.mono_right (ZN _ _)) (λ x hx ↦ by
      have h := g2 x (Finset.mem_insert_of_mem hx)
      rwa [x0 x (b0 x hx).le] at h)
    have hb := g2 d (ZG _ _)
    rw [x0 d le_rfl, Finset.filter_true_of_mem b0] at hb
    have e5 : d ∉ D ∪ E := by
      have ob : d ∉ D := λ hd ↦
        (Q3.mp fg) hd (ZG _ _)
      simp [ob, b6]
    have cc := subsetSumIntervalInsert e5 hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [QF b6, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact cc

/-- A gap bound for the old proper divisors gives a central interval lift
for a prime already present. The divisors of the prime-free cofactor supply
a disjoint budget for the new weights. -/
theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (j7 : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T d8 a4 c2
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Qm hu (Q1 hq.pos a)
  have ke : n < n * q := by
    simpa only [mul_one] using Qf hq.one_lt hn
  have ou : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨f3, b0⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨f3.trans (Qh n q), b0.trans ke⟩
  have bf : Disjoint D E := Finset.sdiff_disjoint.symm
  have fn : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset ou)
  have ee : q ∣ n := by
    have mv : q ∣ q ^ a := by
      simpa only [pow_one] using Zq q ha
    exact QJ mv u
  have hU : u.divisors ⊆ D := by
    have f1 : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have aq : u < n := by
      simpa only [mul_one] using Qf f1 hu
    intro d hd
    have jr := QL hd
    exact Nat.mem_properDivisors.mpr
      ⟨jr.trans (Qh u (q ^ a)), (Qk hu jr).trans_lt aq⟩
  have g2    (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨kj, v6⟩ := ZT.mp hd
    obtain ⟨f3, b0⟩ := Nat.mem_properDivisors.mp kj
    have bn : q ∣ d := by
      by_contra e5
      have i5 := (hq.coprime_iff_not_dvd.mpr e5).symm
      have cb := i5.dvd_of_dvd_mul_right f3
      have k1 : d < n := lt_of_le_of_ne (Qk hn cb)
        (λ b3 ↦ e5 (b3.symm ▸ ee))
      exact v6 (Nat.mem_properDivisors.mpr ⟨cb, k1⟩)
    obtain ⟨w, rfl⟩ := bn
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Ze hq.pos).mp (by simpa only [Q8 n q] using f3),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [Q8 n q] using b0)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have u6     : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Z1.mp hx
      obtain ⟨me, mc⟩ := QI.mp hy
      obtain ⟨dl, dk⟩ := Nat.mem_properDivisors.mp me
      by_cases d0 : q * y ∈ D
      · exact Finset.mem_union_left _ d0
      · have y3 : q * y ∈ (n * q).properDivisors := by
          rw [Q8 n q]
          exact Nat.mem_properDivisors.mpr ⟨Zy q dl, Qf dk hq.pos⟩
        exact Finset.mem_union_right _ (QI.mpr
          ⟨ZT.mpr ⟨y3, d0⟩, Qf mc hq.pos⟩)
    have os : Disjoint u.divisors I := by
      apply Q3.mpr
      intro x hx mg
      obtain ⟨y, _, rfl⟩ := Z1.mp mg
      exact j7 ((Qh q y).trans (QL hx))
    have du := Qq (f := λ x : ℕ ↦ x)
      (Z3 (hU.trans Finset.subset_union_left) u6)
    rw [Zh os, Zh (bf.mono_right (Finset.filter_subset _ _))] at du
    have fc := Qb q (d8 w hw)
    rw [Nat.mul_add] at fc
    have jd : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (λ _ _ _ _ h ↦ mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at fc
    rw [← jd] at fc
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at du
    omega
  have hf := cover_of_fresh_finset_steps a4 bf g2
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Zh bf, fn] at hf
  exact hf

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨c8, k1⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨c8.trans h, k1.trans_le (Qk hm h)⟩

/-- Increasing the exponents of primes already present preserves the
central interval if each prime passes the lift budget at the original core. -/
theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (g1 : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (d5 : DenseLowSums u.properDivisors C G)
    (f6      : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk f6
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using g1
  | prime_mul q k hq ih =>
    intro nl f6
    have hk : 0 < k := ZC nl
    have fh := ih hk (λ p hp na ↦ f6 p hp (QJ na q))
    let n := u * k
    have hn : 0 < n := Qm hu hk
    have jk : u ∣ n := Qh u k
    have b4 := properDivisorSubsetOfDvd hn jk
    have d8 : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Qq b4))
        fh (d5.mono b4)
    obtain ⟨j7, c2⟩ := f6 q hq (Qh q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have ms : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have ee : q ∣ n := Qp j7 k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' ee
    have dr : v * q ^ n.factorization q = n :=
      (Q8 _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have gi : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd jk q)
    have d2 : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      c2.trans (Qe (Qq gi) 1)
    have t4 := cover_raise_existing_prime (C := C) (G := G) hv hq ms ha
      (by simpa only [dr] using d8) (by simpa only [dr] using fh) d2
    simpa only [dr, n, Nat.mul_assoc, Q8 k q] using t4

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- Saturating at most \(r\) fresh prime factors above \(t\) bounds the
deficiency of the current prefix. -/
theorem freshPrime_deficiency_lt {u s t r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hs : s ≤ 2 * u)
    (d6 : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u := by
  have j4 : (0 : ℚ) < u := by exact_mod_cast hu
  have s7 : (1 : ℚ) < t := by exact_mod_cast ht
  have x5 : (0 : ℚ) < t := zero_lt_one.trans s7
  have hz : (0 : ℚ) < ((t : ℚ) - 1) / t := div_pos (Zc.mpr s7) x5
  have ec : ((t : ℚ) / ((t : ℚ) - 1)) ^ r =
      ((((t : ℚ) - 1) / t) ^ r)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [ec, ← div_eq_mul_inv, lt_div_iff₀ (Q1 hz r)] at d6
  have fu : ((t : ℚ) - 1) / t - 1 = -(1 / (t : ℚ)) := by
    rw [sub_div, div_self x5.ne', sub_sub_cancel_left]
  have ce := one_add_mul_sub_le_pow ((by norm_num : (-1 : ℚ) ≤ 0).trans hz.le) r
  rw [fu, mul_neg, ← sub_eq_add_neg, mul_one_div] at ce
  have e6 := ZB
    ((lt_div_iff₀ j4).mp ((Qi ce (by norm_num : (0 : ℚ) ≤ 2)).trans_lt
      d6)) x5
  have fi : 2 * (1 - (r : ℚ) / t) * (u : ℚ) * (t : ℚ) =
      2 * (u : ℚ) * (t : ℚ) - 2 * (r : ℚ) * (u : ℚ) := by
    calc
      _ = 2 * (u : ℚ) * ((1 - (r : ℚ) / t) * (t : ℚ)) := by ring
      _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ x5.ne']; ring
  rw [fi] at e6
  have hq : (2 * (u : ℚ) - s) * (t : ℚ) < 2 * (r : ℚ) * (u : ℚ) := by
    nlinarith only [e6]
  exact_mod_cast (show (((2 * u - s : ℕ) : ℚ) * (t : ℚ)) < 2 * (r : ℚ) * (u : ℚ) by
    simpa only [QW hs, Nat.cast_mul, Nat.cast_ofNat] using hq)

/-- The bound on the next prime and the accompanying lower bound on the sum
of the proper divisors, written without rational denominators. -/
theorem freshPrimeBudget_of_ratio {u s t P r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (dt : u ≤ s) (hs : s ≤ 2 * u) (hP : 2 * r ≤ P) (m8 : P ≤ t)
    (d6 : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u ∧ (P - 2 * r) * u < P * (s - u) := by
  have t9 := freshPrime_deficiency_lt hu ht hs d6
  have bd := (Qb (2 * u - s) m8).trans_lt t9
  have a5 : 2 * u - s + (s - u) = u := by omega
  have h₁ := congrArg (λ n : ℕ ↦ P * n) a5
  have h₂ := congrArg (λ n : ℕ ↦ n * u) (Qd hP)
  simp only [Nat.mul_add, Nat.add_mul] at h₁ h₂
  rw [Nat.mul_comm (2 * u - s) P] at bd
  exact ⟨t9, by omega⟩

/-- The fresh-prime budget for a deficient prefix, given a saturated upper
bound from its smallest possible new prime. -/
theorem freshPrimeBudget {u t P r : ℕ} (hu : 0 < u) (c0 : u.Deficient)
    (ht : 1 < t) (hP : 2 * r ≤ P) (m8 : P ≤ t)
    (d6 : 2 < u.abundancyIndex * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have a5 : (∑ d ∈ u.divisors, d) = (∑ d ∈ u.properDivisors, d) + u :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have dt : u ≤ ∑ d ∈ u.divisors, d := by omega
  have hs : (∑ d ∈ u.divisors, d) ≤ 2 * u := by
    unfold Nat.Deficient at c0
    omega
  have h := freshPrimeBudget_of_ratio hu ht dt hs hP m8 d6
  simpa only [a5, Nat.add_sub_cancel_right] using h

/-- The divisor-sum ratio of a fresh cofactor with at most (r) prime
factors is at most the product obtained by saturating each at (t). -/
theorem abundancyIndex_le_pow_of_fresh_primes {v t r : ℕ} (hv : 0 < v) (ht : 1 < t)
    (i7 : v.primeFactors.card ≤ r) (g0 : ∀ p ∈ v.primeFactors, t ≤ p) :
    v.abundancyIndex ≤ ((t : ℚ) / ((t : ℚ) - 1)) ^ r := by
  let localIndex (p : ℕ) : ℚ :=
    (∑ i ∈ Finset.range (v.factorization p + 1), (p : ℚ) ^ i) /
      (p : ℚ) ^ v.factorization p
  have ex : v.abundancyIndex = ∏ p ∈ v.primeFactors, localIndex p := by
    have g3 := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hv.ne'
    rw [Qt] at g3
    simp only [mul_one] at g3
    rw [Nat.abundancyIndex, g3]
    conv_lhs => arg 2; rw [Nat.prod_primeFactors_pow_factorization hv.ne']
    simp only [localIndex, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Zi]
  have s7 : (1 : ℚ) < t := by exact_mod_cast ht
  have v0 : (1 : ℚ) ≤ (t : ℚ) / ((t : ℚ) - 1) := by
    exact (one_le_div (Zc.mpr s7)).mpr (by linarith)
  rw [ex]
  refine (Finset.prod_le_prod (g := λ _ ↦ (t : ℚ) / ((t : ℚ) - 1))
    (λ p _ ↦ ?_) (λ p hp ↦ ?_)).trans ?_
  · unfold localIndex
    exact Z9 (Finset.sum_nonneg λ _ _ ↦ Z7 (QT p) _)
      (Z7 (QT p) _)
  · have c4  : (t : ℚ) ≤ p := by exact_mod_cast g0   p hp
    have eg := s7.trans_le c4
    calc
      localIndex p ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        unfold localIndex
        rw [div_le_div_iff₀ (Q1 (show (0 : ℚ) < p by linarith) _) (Zc.mpr eg),
          geom_sum_mul, pow_succ]
        linarith
      _ ≤ (t : ℚ) / ((t : ℚ) - 1) := by
        rw [div_le_div_iff₀ (Zc.mpr eg) (Zc.mpr s7)]
        nlinarith
  · rw [Finset.prod_const]
    exact pow_le_pow_right₀ v0 i7

/-- Apply the budget to an actual abundant coprime extension whose fresh
primes are at least (t). -/
theorem freshPrimeBudget_of_coprime_completion {u v t P r : ℕ}
    (c0 : u.Deficient) (i5 : u.Coprime v) (w2 : (u * v).Abundant)
    (ht : 1 < t) (hP : 2 * r ≤ P) (m8 : P ≤ t)
    (i7 : v.primeFactors.card ≤ r) (g0 : ∀ p ∈ v.primeFactors, t ≤ p) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hu := Nat.pos_of_mul_pos_right w2.pos
  have hv := ZC w2.pos
  have ey := Nat.abundant_iff_two_lt_abundancyIndex.mp w2
  have e6 : (u * v).abundancyIndex = u.abundancyIndex * v.abundancyIndex := by
    simp only [Nat.abundancyIndex, i5.sum_divisors_mul, Nat.cast_mul, div_mul_div_comm]
  rw [e6] at ey
  have co : 0 ≤ u.abundancyIndex := by unfold Nat.abundancyIndex; positivity
  exact freshPrimeBudget hu c0 ht hP m8
    (ey.trans_le   (Qi
      (abundancyIndex_le_pow_of_fresh_primes hv ht i7 g0) co))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private def primeLayers (p : ℕ) (full : List ℕ) : ℕ → List ℕ
  | 0 => []
  | e + 1 => primeLayers p full e ++ full.map (p ^ e * ·)

/-- Read the full layers in exponent order, then the final proper-divisor layer. -/
def primePowerProperDivisorList (u p e : ℕ) (ds : List ℕ) : List ℕ :=
  primeLayers p (ds ++ [u]) e ++ ds.map (p ^ e * ·)

/-- The maximum of the first and last full layer bounds and the final proper
layer bound. Here `s` is the sum of all divisors of the cofactor `u`. -/
def layeredGapBound (u p s g : ℕ) : ℕ → ℕ
  | 0 => g
  | e + 1 =>
    let f := max g (2 * u - s)
    max (max f (p ^ e * f - s * ((p ^ e - 1) / (p - 1))))
      (p ^ (e + 1) * g - s * ((p ^ (e + 1) - 1) / (p - 1)))

private theorem mem_primeLayers {p e d : ℕ} {full : List ℕ} :
    d ∈ primeLayers p full e ↔ ∃ j < e, ∃ b ∈ full, d = p ^ j * b := by
  induction e with
  | zero => simp [primeLayers]
  | succ e ih =>
    simp only [primeLayers, List.mem_append, ih, List.mem_map]
    constructor
    · rintro (⟨j, hj, b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact ⟨j, hj.trans (Nat.lt_succ_self _), b, hb, rfl⟩
      · exact ⟨e, Nat.lt_succ_self _, b, hb, rfl⟩
    · rintro ⟨j, hj, b, hb, rfl⟩
      by_cases h : j = e
      · subst j
        exact Or.inr ⟨b, hb, rfl⟩
      · exact Or.inl ⟨j, by omega, b, hb, rfl⟩

private theorem nodup_append_primeLayer {p e : ℕ} {full tail : List ℕ} (hp : 0 < p)
    (f8 : ∀ b ∈ full, ¬ p ∣ b) (y1 : (primeLayers p full e).Nodup) (a3 : tail.Nodup) :
    (primeLayers p full e ++ tail.map (p ^ e * ·)).Nodup := by
  apply QB.mpr
  refine ⟨y1, a3.map (mul_right_injective₀ (pow_ne_zero e hp.ne')), ?_⟩
  intro d hd d' n6 b3
  obtain ⟨j, hj, b, hb, rfl⟩ := mem_primeLayers.mp hd
  obtain ⟨b', _, rfl⟩ := Q0.mp n6
  have f1 : p ^ (j + 1) ∣ p ^ e * b' :=
    (Zq p (Zw hj)).trans (Qh _ _)
  rw [← b3, pow_succ] at f1
  exact f8 b hb ((Ze (Q1 hp j)).mp f1)

/-- The layered list enumerates the proper divisors exactly once. -/
theorem primePowerProperDivisorList_spec {u p e : ℕ} {ds : List ℕ} (hu : 0 < u)
    (hp : p.Prime) (i1 : ¬ p ∣ u) (b6 : ds.Nodup) (f9 : ds.toFinset = u.properDivisors) :
    (primePowerProperDivisorList u p e ds).Nodup ∧
      (primePowerProperDivisorList u p e ds).toFinset = (u * p ^ e).properDivisors := by
  let full := ds ++ [u]
  have t8 : u ∉ ds := λ h ↦ Nat.self_notMem_properDivisors (f9 ▸ List.mem_toFinset.mpr h)
  have f8 : full.toFinset = u.divisors := by
    rw [← Nat.insert_self_properDivisors hu.ne', ← f9]
    ext d
    simp [full]
  have da : full.Nodup := by
    apply QB.mpr
    refine ⟨b6, by simp, ?_⟩
    intro b hb c hc jt
    rw [List.mem_singleton.mp hc] at jt
    exact t8 (jt ▸ hb)
  have v4 (b : ℕ) (hb : b ∈ full) : b ∣ u :=
    QL (f8 ▸ List.mem_toFinset.mpr hb)
  have d4 (b : ℕ) (hb : b ∈ full) : ¬ p ∣ b := λ hd ↦ i1 (hd.trans (v4 b hb))
  have y1 (j : ℕ) : (primeLayers p full j).Nodup := by
    induction j with
    | zero => simp [primeLayers]
    | succ j ih => exact nodup_append_primeLayer hp.pos d4 ih da
  refine ⟨nodup_append_primeLayer hp.pos d4 (y1 e) b6, ?_⟩
  ext d
  change d ∈ (primeLayers p full e ++ ds.map (p ^ e * ·)).toFinset ↔ _
  rw [List.mem_toFinset, List.mem_append, mem_primeLayers, List.mem_map, Nat.mem_properDivisors]
  constructor
  · rintro (⟨j, hj, b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · have m2 := v4 b hb
      refine ⟨?_, ?_⟩
      · simpa only [Q8 u (p ^ e)] using mul_dvd_mul (Zq p hj.le) m2
      · calc
          _ ≤ p ^ j * u := Qb _ (Qk hu m2)
          _ < p ^ e * u := Qx (pow_lt_pow_right₀ hp.one_lt hj) hu
          _ = _ := Q8 _ _
    · obtain ⟨m2, b0⟩ := Nat.mem_properDivisors.mp (f9 ▸ List.mem_toFinset.mpr hb)
      rw [Q8 u (p ^ e)]
      exact ⟨Zy _ m2, Qf b0 (Q1 hp.pos e)⟩
  · rintro ⟨f3, b0⟩
    obtain ⟨b, q, m2, hq, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul f3
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hq
    by_cases pv : j = e
    · subst j
      have bb : b ∈ u.properDivisors := Nat.mem_properDivisors.mpr
        ⟨m2, (Nat.mul_lt_mul_right (Q1 hp.pos e)).mp b0⟩
      exact Or.inr ⟨b, List.mem_toFinset.mp (f9.symm ▸ bb), Q8 _ _⟩
    · have bb : b ∈ u.divisors := Zg.mpr ⟨m2, hu.ne'⟩
      exact Or.inl ⟨j, by omega, b, List.mem_toFinset.mp (f8.symm ▸ bb), Q8 _ _⟩

private theorem prefixGapBound_mono {G H : ℕ} {ds : List ℕ}
    (h : PrefixGapBound G ds) (jx : G ≤ H) : PrefixGapBound H ds := by
  induction ds generalizing G H with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, a3⟩ := h
    exact ⟨hd.trans jx, ih a3 (Qe jx d)⟩

private theorem prefixGapBound_append {G : ℕ} {xs ys : List ℕ}
    (hx : PrefixGapBound G xs) (hy : PrefixGapBound (G + xs.sum) ys) :
    PrefixGapBound G (xs ++ ys) := by
  induction xs generalizing G with
  | nil => simpa using hy
  | cons d ds ih =>
    obtain ⟨hd, a3⟩ := hx
    refine ⟨hd, ih a3 ?_⟩
    simpa only [List.sum_cons, add_assoc] using hy

private theorem sum_scaledList (v : ℕ) (ds : List ℕ) : (ds.map (v * ·)).sum = v * ds.sum := by
  simpa only [List.map_id, id_eq] using ZH ds id v

private theorem sum_primeLayers (p : ℕ) (full : List ℕ) (e : ℕ) :
    (primeLayers p full e).sum = full.sum * ∑ j ∈ range e, p ^ j := by
  induction e with
  | zero => simp [primeLayers]
  | succ e ih =>
    rw [primeLayers, List.sum_append, ih, sum_scaledList, sum_range_succ, Nat.mul_add,
      Q8 (p ^ e) full.sum]

private theorem prefixGapBound_primeLayers {p H f : ℕ} {full : List ℕ} {e : ℕ}
    (f8 : PrefixGapBound f full)
    (c2 : ∀ j < e, p ^ j * f - full.sum * (∑ i ∈ range j, p ^ i) ≤ H) :
    PrefixGapBound H (primeLayers p full e) := by
  induction e with
  | zero => trivial
  | succ e ih =>
    rw [primeLayers]
    refine prefixGapBound_append (ih (λ j hj ↦ c2 j (hj.trans (Nat.lt_succ_self _)))) ?_
    have hb := c2 e (Nat.lt_succ_self _)
    exact prefixGapBound_mono (f8.scale (p ^ e)) (by rw [sum_primeLayers]; omega)

/-- Within the full layers the difference is monotone in one direction,
according to which of `s` and `(p - 1) * f` is greater. -/
private theorem layerGap_le_endpoints {p s f e j : ℕ} (hp : 1 ≤ p) (hj : j ≤ e) :
    p ^ j * f - s * (∑ i ∈ range j, p ^ i) ≤
      max f (p ^ e * f - s * (∑ i ∈ range e, p ^ i)) := by
  let F (i : ℕ) := p ^ i * f - s * (∑ k ∈ range i, p ^ k)
  change F j ≤ max f (F e)
  have ot : F 0 = f := by simp [F]
  have hF (i : ℕ) : F (i + 1) =
      (p ^ i * f + p ^ i * ((p - 1) * f)) -
        (s * (∑ k ∈ range i, p ^ k) + p ^ i * s) := by
    have nc : f + (p - 1) * f = p * f := by
      calc
        _ = (1 + (p - 1)) * f := by rw [Nat.add_mul, one_mul]
        _ = _ := by rw [show 1 + (p - 1) = p by omega]
    dsimp only [F]
    rw [sum_range_succ, Nat.mul_add, Q8 s (p ^ i), ← Nat.mul_add, nc,
      pow_succ, mul_assoc]
  by_cases h : s ≤ (p - 1) * f
  · have hm : Monotone F := monotone_nat_of_le_succ λ i ↦ by
      have hi := Qb (p ^ i) h
      rw [hF i]
      unfold F
      omega
    exact (hm hj).trans (le_max_right _ _)
  · have hm : Antitone F := antitone_nat_of_succ_le λ i ↦ by
      have hi := Qb (p ^ i) (Nat.le_of_not_ge h)
      rw [hF i]
      unfold F
      omega
    have hh := hm (ZL j)
    rw [ot] at hh
    exact hh.trans (le_max_left _ _)

/-- The layered enumeration is duplicate-free, contains exactly the proper
divisors of `u * p ^ e`, and has the endpoint bound computed by `layeredGapBound`. -/
theorem layeredGapBound_sound {u p e g : ℕ} {ds : List ℕ} (hu : 0 < u)
    (hp : p.Prime) (i1 : ¬ p ∣ u) (b6 : ds.Nodup) (f9 : ds.toFinset = u.properDivisors)
    (d8 : PrefixGapBound g ds) :
    let ws := primePowerProperDivisorList u p e ds
    ws.Nodup ∧ ws.toFinset = (u * p ^ e).properDivisors ∧
      PrefixGapBound (layeredGapBound u p (∑ d ∈ u.divisors, d) g e) ws := by
  obtain ⟨hn, hd⟩ := primePowerProperDivisorList_spec (e := e) hu hp i1 b6 f9
  refine ⟨hn, hd, ?_⟩
  cases e with
  | zero => simpa [layeredGapBound, primePowerProperDivisorList, primeLayers] using d8
  | succ e =>
    let full := ds ++ [u]
    let s := ∑ d ∈ u.divisors, d
    let f := max g (2 * u - s)
    let H := layeredGapBound u p s g (e + 1)
    have hT : ds.sum = ∑ d ∈ u.properDivisors, d := by
      rw [← f9, sum_toFinset_of_nodup b6]
    have hs : s = ds.sum + u := by
      rw [hT]
      exact Nat.sum_divisors_eq_sum_properDivisors_add_self
    have v3 : full.sum = s := by simp [full, hs]
    have f8 : PrefixGapBound f full := by
      apply prefixGapBound_append (prefixGapBound_mono d8 (le_max_left g (2 * u - s)))
      refine ⟨?_, trivial⟩
      have hf : 2 * u - s ≤ f := le_max_right _ _
      omega
    have ir : max f (p ^ e * f - s * (∑ i ∈ range e, p ^ i)) ≤ H := by
      rw [Nat.geomSum_eq hp.two_le]
      exact le_max_left _ _
    have gp : p ^ (e + 1) * g - s * (∑ i ∈ range (e + 1), p ^ i) ≤ H := by
      rw [Nat.geomSum_eq hp.two_le]
      exact le_max_right _ _
    have hb (j : ℕ) (hj : j < e + 1) : p ^ j * f - full.sum * (∑ i ∈ range j, p ^ i) ≤ H := by
      rw [v3]
      exact (layerGap_le_endpoints hp.one_lt.le (Nat.le_of_lt_succ hj)).trans ir
    change PrefixGapBound H (primeLayers p full (e + 1) ++ ds.map (p ^ (e + 1) * ·))
    apply prefixGapBound_append (prefixGapBound_primeLayers f8 hb)
    exact prefixGapBound_mono (d8.scale (p ^ (e + 1))) (by rw [sum_primeLayers, v3]; omega)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def coordinateGap : Coordinates → ℕ
  | [] => 0
  | (p, e) :: xs => layeredGapBound (number xs) p (divisorSum xs) (coordinateGap xs) e

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply QE.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := Q0.mp hw
  rw [← pow_one p]
  exact Zl _ _ hp (hv x hx) (hf x hx)

theorem coordinateGap_sound {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∃ ds : List ℕ, ds.Nodup ∧ ds.toFinset = (number fs).properDivisors ∧
      PrefixGapBound (coordinateGap fs) ds := by
  induction fs with
  | nil => exact ⟨[], by simp [number, PrefixGapBound]⟩
  | cons x xs ih =>
    obtain ⟨p, e⟩ := x
    have a3 : PrimeCoordinates xs :=
      ⟨λ x hx ↦ hv.1 x (Qg _ hx), (Qw.mp hv.2).2⟩
    have hp := hv.1 (p, e) (by simp)
    have hf := hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp a3.1
      (λ x hx ↦ Nat.ne_of_lt ((Qw.mp hv.2).1 x hx)))
    obtain ⟨ds, hn, hd, hg⟩ := ih a3
    refine ⟨primePowerProperDivisorList (number xs) p e ds, ?_⟩
    simpa only [coordinateGap, number_cons, Q8 (p ^ e), ← divisorSum_eq a3] using
      layeredGapBound_sound (e := e) (number_pos a3.1) hp hf hn hd hg

theorem erase_coordinate {fs : Coordinates} {p e : ℕ}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) :
    let rest := fs.erase (p, e)
    PrimeCoordinates rest ∧ p.Prime ∧ ¬p ∣ number rest ∧ number fs = number rest * p ^ e := by
  intro rest
  have f4 : PrimeCoordinates rest :=
    ⟨λ x hx ↦ hv.1 x (List.erase_subset hx), hv.2.erase (p, e)⟩
  have hp := hv.1 (p, e) hm
  have o9 : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    List.pairwise_map.mpr (hv.2.imp λ h ↦ Nat.ne_of_lt h)
  have bq := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (bq.map Prod.fst).nodup_iff.mp o9
    exact (Z5.mp hd).1
  have d4 (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨f4, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp f4.1 d4), ?_⟩
  have g7 := (bq.map (λ x ↦ x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using g7

/-- A covered interval reaching the midpoint of the full divisor total
extends to its reflection by taking complements. -/
theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (a2 : lo ≤ hi)
    (f7 : hi ≤ ∑ d ∈ n.properDivisors, d)
    (y4 : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases n4 : x ≤ hi
  · exact h x hx n4
  · exact subsetSumIntervalReflect h a2 f7 x (by omega) hy

structure CentralCoverData where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

def CentralCoverData.ok (data : CentralCoverData) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  divisorListOk n (data.seed ++ data.growth) &&
    bitIntervalOk data.seed data.low data.seedHigh &&
    growIntervalOk data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem CentralCoverData.sound {data : CentralCoverData} {n total : ℕ}
    (a5 : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← a5]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (a5.symm ▸ h.2.2.1) (a5.symm ▸ h.2.2.2)

private theorem properSum_coordinatePower {rest : Coordinates} {p : ℕ}
    (hv : PrimeCoordinates rest) (hp : p.Prime) (hf : ¬ p ∣ number rest) (e : ℕ) :
    ∑ d ∈ (number rest * p ^ e).properDivisors, d =
      divisorSum rest * powerSum p e - number rest * p ^ e := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number rest * p ^ e)
  rw [((hp.coprime_iff_not_dvd.mpr hf).symm.pow_right e).sum_divisors_mul,
    Qv hp, ← powerSum_eq_sum, ← divisorSum_eq hv] at hs
  omega

def liftCoverOk (fs : Coordinates) (p e a : ℕ) (data : CentralCoverData) : Bool :=
  let rest := fs.erase (p, e)
  let u := number rest
  let s := divisorSum rest
  let m := u * p ^ a
  let T := s * powerSum p a - m
  let v := p ^ (a + 1)
  data.ok m T &&
    decide (a ≤ e ∧ 0 < data.low ∧
      v * coordinateGap rest + 2 * data.low ≤ T + 1 ∧
      m + 2 * data.low ≤ T + v * (s - u) + 1)

/-- A small central certificate at one exponent verifies the interval for
the original core. The cofactor gap bound is evaluated arithmetically. -/
theorem liftCoverOk_sound {fs : Coordinates} {p e a : ℕ} {data : CentralCoverData}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) (h : liftCoverOk fs p e a data = true) :
    Covered (number fs).properDivisors data.low (divisorSum fs - number fs - data.low) := by
  obtain ⟨f4, hp, hf, g7⟩ := erase_coordinate hv hm
  let rest := fs.erase (p, e)
  obtain ⟨ds, hd, f9, d8⟩ := coordinateGap_sound f4
  simp only [liftCoverOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have a5 := properSum_coordinatePower f4 hp hf a
  have a4 := CentralCoverData.sound a5 h.1
  have j9 : ∑ d ∈ (number rest).properDivisors, d = divisorSum rest - number rest := by
    have ht := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number rest)
    rw [← divisorSum_eq f4] at ht
    dsimp [rest] at ht ⊢
    omega
  have w5 := cover_raise_coprime_prime_power_add (a := a)
    (number_pos f4.1) hp hf h.2.2.1 hd f9 d8
    (by rw [a5]; exact a4) (by rw [a5]; exact h.2.2.2.1)
    (by rw [a5, j9]; exact h.2.2.2.2) (e - a)
  rw [QN h.2.1, ← g7] at w5
  have hT := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hT
  rw [show divisorSum fs - number fs = ∑ d ∈ (number fs).properDivisors, d by omega]
  exact w5

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem affine_mul_bound_of_le {base u a b c : ℕ}
    (b7 : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have o1 : a ≤ b := (Qu b7).mp (ZK (QQ _ _) h)
  have hd := Qb (b - a) hu
  have hb := Qd o1
  have fj := congrArg (· * base) hb
  have cd := congrArg (· * u) hb
  rw [Nat.add_mul] at fj cd
  omega

/-- The two initial rational budget tests, cleared of denominators. -/
def FreshIntervalBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * G * Z + M * K ≤ M * R ∧ Z + K ≤ (P + 1) * R

instance (base P r C G M : ℕ) : Decidable (FreshIntervalBudget base P r C G M) := by
  unfold FreshIntervalBudget
  infer_instance

theorem FreshIntervalBudget.lift {base P r C G M u v p a : ℕ}
    (d2 : FreshIntervalBudget base P r C G M) (b7 : 0 < base) (d7 : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (m8 : P ≤ p)
    (hp : p.Prime) (i1 : ¬ p ∣ u) (c0 : u.Deficient)
    (i5 : u.Coprime v) (hA : (u * v).Abundant)
    (i7 : v.primeFactors.card ≤ r) (g0 : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (d8 : GapUpTo u G)
    (a4 : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  let delta := 2 * u - ∑ d ∈ u.divisors, d
  let k := 2 * C - 1
  have hu := b7.trans_le d7
  have t0 : 0 < P := ZL _ |>.trans_lt hP
  have hT : T < u := c0
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
  have o0 : 0 < delta := by dsimp [delta, T] at *; omega
  have or : 0 < M := Zo hM o0
  have be := Qk o0 hM
  have ⟨w8, s4⟩ :=
    freshPrimeBudget_of_coprime_completion c0 i5 hA hp.one_lt hP.le m8 i7 g0
  change delta * p < 2 * r * u at w8
  change (P - 2 * r) * u < P * T at s4
  have oj : (2 * r * G * P) * u + M * (k * P) ≤ (M * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le b7 d7
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using d2.1
  have fj  : p * G + k ≤ T := by
    apply (Qu (Qm or t0)).mp
    calc
      (p * G + k) * (M * P) ≤ (2 * r * G * P) * u + M * (k * P) := by
        have hm := Qc (G * P)
          ((Qc p be).trans w8.le)
        rw [Nat.add_mul]
        apply Nat.add_le_add
        · simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hm
        · exact le_of_eq (by ac_rfl)
      _ ≤ (M * (P - 2 * r)) * u := oj
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Qb M s4.le
  have oi : P * u + k * P ≤ ((P + 1) * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le b7 d7
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using d2.2
  have cd  : u + k ≤ (p + 1) * T := by
    apply (Qu t0).mp
    calc
      (u + k) * P = P * u + k * P := by rw [Nat.add_mul, Q8 u P]
      _ ≤ ((P + 1) * (P - 2 * r)) * u := oi
      _ ≤ ((P + 1) * T) * P := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Qb (P + 1) s4.le
      _ ≤ ((p + 1) * T) * P := by
        exact Qc P (Qc T (Zf m8))
  have ha := cover_raise_coprime_prime_power_add (a := 0) hu hp i1 hC
    (QD _ _) (Finset.sort_toFinset _ _) d8.prefixGapBound_sort
  simp only [pow_zero, mul_one, zero_add, pow_one] at ha
  refine ha a4 (by dsimp [k] at fj; omega) ?_ a
  change u + 2 * C ≤ T + p * T + 1
  rw [Nat.add_mul, Nat.one_mul] at cd
  dsimp [k] at cd
  omega

theorem coordinatePrime_dvd_exists {p : ℕ} {ys : Coordinates} (hp : p.Prime)
    (b8 : ∀ x ∈ ys, x.1.Prime) (hd : p ∣ number ys) : ∃ x ∈ ys, x.1 = p := by
  induction ys with
  | nil =>
    have h := Zs.mp (show p ∣ 1 by simpa [number] using hd)
    exact (hp.ne_one h).elim
  | cons y ys ih =>
    rw [number_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases (QS (b8 y (by simp))).mp (hp.dvd_of_dvd_pow h) with h | h
      · exact (hp.ne_one h).elim
      · exact ⟨y, by simp, h.symm⟩
    · obtain ⟨q, hq, he⟩ := ih (λ x hx ↦ b8 x (Qg _ hx)) h
      exact ⟨q, Qg _ hq, he⟩

theorem primeFactors_card_number_le {ys : Coordinates} (hv : ∀ x ∈ ys, x.1.Prime) :
    (number ys).primeFactors.card ≤ ys.length := by
  have b4 : (number ys).primeFactors ⊆ (ys.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨x, hx, he⟩ := coordinatePrime_dvd_exists
      (Nat.prime_of_mem_primeFactors hp) hv (Nat.dvd_of_mem_primeFactors hp)
    exact List.mem_toFinset.mpr (Q0.mpr ⟨x, hx, he⟩)
  exact (card_le_card b4).trans (by simpa using List.toFinset_card_le (ys.map Prod.fst))

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (jj : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, b0⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans jj, b0.trans_le (Qk hv jj)⟩

private theorem tailFits_mono_start {xs : Coordinates} {p q : ℕ} (d7 : p ≤ q)
    (h : TailFits q xs) : TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨u, e⟩ := x
    exact ⟨d7.trans h.1, h.2⟩

/-- Follow the actual prime-power tail of a primitive abundant completion.
Every unfinished prefix is deficient, which supplies the fresh-prime bound
at each step. The two division-free budget inequalities remain valid as the
prefix grows. -/
theorem cover_fresh_tail_with_lift {base P r C G M u : ℕ} {ys : Coordinates}
    (b7 : 0 < base) (m2 : base ≤ u) (hG : 0 < G)
    (lift : ∀ {x v p a}, base ≤ x → P ≤ p → p.Prime → ¬ p ∣ x → x.Deficient →
      x.Coprime v → (x * v).Abundant → v.primeFactors.card ≤ r →
      (∀ q ∈ v.primeFactors, p ≤ q) → M ∣ (2 * x - ∑ d ∈ x.divisors, d) →
      GapUpTo x G →
      Covered x.properDivisors C ((∑ d ∈ x.properDivisors, d) - C) →
      Covered (x * p ^ a).properDivisors C ((∑ d ∈ (x * p ^ a).properDivisors, d) - C))
    (hv : PrimeCoordinates ys) (a3 : TailFits P ys) (hr : ys.length ≤ r)
    (i5 : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (b1 : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (g3 : M ∣ ∑ d ∈ u.divisors, d) (t2 : M ∣ 2 * u)
    (f5 : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (d5 : DenseLowSums u.properDivisors C G)
    (a4 : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
  induction ys generalizing u with
  | nil => simpa [number] using a4
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨m8, _, hp, _, he, u0⟩ := a3
    have hu : 0 < u := b7.trans_le m2
    have m3 : PrimeCoordinates ys :=
      ⟨λ x hx ↦ hv.1 x (Qg _ hx), (Qw.mp hv.2).2⟩
    have nv : 1 ≤ e := by omega
    have g7 : 1 < number ((p, e) :: ys) := by
      rw [number_cons]
      have hw : p ≤ p ^ e := by simpa using Ql hp.pos nv
      exact (hp.one_lt.trans_le hw).trans_le (Qo _ (number_pos m3.1))
    have c0 : u.Deficient := b1 u (Nat.mem_properDivisors.mpr
      ⟨Qh _ _, by simpa using Qf g7 hu⟩)
    have hM := Z2 t2 g3
    have gt (q : ℕ) (hq : q ∈ (number ((p, e) :: ys)).primeFactors) : p ≤ q := by
      obtain ⟨x, hx, jh⟩ := coordinatePrime_dvd_exists (Nat.prime_of_mem_primeFactors hq)
        hv.1 (Nat.dvd_of_mem_primeFactors hq)
      rcases Q2.mp hx with rfl | hx
      · exact jh.symm ▸ le_rfl
      · exact jh ▸ ((Qw.mp hv.2).1 x hx).le
    have i1 : u.Coprime p := by
      apply i5.of_dvd_right
      rw [number_cons]
      exact (ZF p (by omega : e ≠ 0)).trans (Qh _ _)
    have hc : Covered (u * p ^ e).properDivisors C
        ((∑ d ∈ (u * p ^ e).properDivisors, d) - C) :=
      lift m2 m8 hp (hp.coprime_iff_not_dvd.mp i1.symm) c0
        i5 hA ((primeFactors_card_number_le hv.1).trans hr) gt hM
        (gapUpTo_of_central_and_low hG f5 a4 d5) a4
    let u' := u * p ^ e
    have t8 : 0 < u' := Qm hu (Q1 hp.pos _)
    have f3 : u ∣ u' := Qh _ _
    have b4 := properDivisors_subset_of_dvd t8 f3
    have b3 : u * number ((p, e) :: ys) = u' * number ys := by
      rw [number_cons, Nat.mul_assoc]
    rw [b3] at hA b1 ⊢
    apply ih (m2.trans (Qk t8 f3)) m3 _ _ _ hA b1 _ _
      (f5.trans (Qq b4)) (d5.mono b4) hc
    · exact tailFits_mono_start (show P ≤ p + 2 by omega) u0
    · exact (Nat.le_succ _).trans hr
    · apply Nat.Coprime.mul_left
      · apply i5.of_dvd_right
        rw [number_cons]
        exact QV _ _
      · apply Nat.Coprime.pow_left
        exact coprime_coordinateProduct hp m3.1
          (λ x hx ↦ ((Qw.mp hv.2).1 x hx).ne)
    · change M ∣ ∑ d ∈ (u * p ^ e).divisors, d
      rw [(i1.pow_right e).sum_divisors_mul]
      exact g3.trans (Qh _ _)
    · exact t2.trans (by dsimp [u']; rw [← Nat.mul_assoc]; exact Qh _ _)

theorem cover_fresh_tail {base P r C G M u : ℕ} {ys : Coordinates}
    (b7 : 0 < base) (m2 : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (d2 : FreshIntervalBudget base P r C G M)
    (hv : PrimeCoordinates ys) (a3 : TailFits P ys) (hr : ys.length ≤ r)
    (i5 : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (b1 : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (g3 : M ∣ ∑ d ∈ u.divisors, d) (t2 : M ∣ 2 * u)
    (f5 : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (d5 : DenseLowSums u.properDivisors C G)
    (a4 : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift b7 m2 hG (λ hx ↦ d2.lift b7 hx hC hP)
    hv a3 hr i5 hA b1 g3 t2 f5 d5 a4


end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private def properSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

private theorem sumDivisors_fresh_pow {u q : ℕ} (hq : q.Prime) (j7 : ¬ q ∣ u)
    (a : ℕ) :
    (∑ d ∈ (u * q ^ a).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1), q ^ j := by
  rw [((hq.coprime_iff_not_dvd.mpr j7).symm.pow_right a).sum_divisors_mul,
    Qv hq]

private theorem properSum_fresh_pow_step {u q : ℕ} (hq : q.Prime) (j7 : ¬ q ∣ u)
    (a : ℕ) :
    properSum (u * q ^ (a + 1)) = properSum (u * q ^ a) + q ^ (a + 1) * properSum u +
      u * q ^ a := by
  have h := calc
    (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
        (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1 + 1), q ^ j :=
      sumDivisors_fresh_pow hq j7 (a + 1)
    _ = (∑ d ∈ (u * q ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * q ^ (a + 1) := by
      rw [sum_range_succ, Nat.mul_add, sumDivisors_fresh_pow hq j7 a]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u), Nat.add_mul,
    Q8 (∑ d ∈ u.properDivisors, d)] at h
  unfold properSum
  omega

private theorem properSum_scale_le_fresh_pow {u q : ℕ} (hq : q.Prime) (j7 : ¬ q ∣ u)
    (a : ℕ) : q * properSum (u * q ^ a) ≤ properSum (u * q ^ (a + 1)) := by
  have h : (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
      q * (∑ d ∈ (u * q ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_fresh_pow hq j7 (a + 1), sumDivisors_fresh_pow hq j7 a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have u6 : u * q ^ (a + 1) = q * (u * q ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [u6]
  unfold properSum
  omega

private theorem cover_raise_fresh_pow_alternate {u q a C G : ℕ} {ds : List ℕ}
    (hu : 1 < u) (hq : q.Prime) (j7 : ¬ q ∣ u) (b6 : ds.Nodup)
    (f9 : ds.toFinset = u.properDivisors.erase 1) (d8 : PrefixGapBound (G + 1) ds) :
    let m := u * q ^ a
    let v := q ^ (a + 1)
    let T := properSum m
    Covered m.properDivisors C (T - C) →
      v + 2 * C ≤ T + 1 →
      m + 2 * C ≤ T + v + 1 →
      v * G + 2 * C ≤ T + m + 1 →
      Covered (u * q ^ (a + 1)).properDivisors C (properSum (u * q ^ (a + 1)) - C) := by
  intro m v T a4 i6 o3 q2
  let n := u * q ^ (a + 1)
  let ws := ds.map (v * ·)
  have hv : 0 < v := Q1 hq.pos _
  have hm : 0 < m := Qm (Q7.trans hu) (Q1 hq.pos _)
  have hn : n = m * q := by simp only [n, m, pow_succ, mul_assoc]
  have m9 : ¬ v ∣ m := by
    intro h
    apply j7
    apply (Ze (Q1 hq.pos a)).mp
    simpa only [v, m, pow_succ, Q8 q, Q8 u] using h
  have s6 : v ≠ m := λ he ↦ m9 (he ▸ dvd_rfl)
  have cn : v ∉ m.properDivisors := λ h ↦ m9 (Nat.mem_properDivisors.mp h).1
  have cx : m ∉ insert v m.properDivisors := by
    intro h
    rcases QH.mp h with he | af
    · exact s6 he.symm
    · exact Nat.self_notMem_properDivisors af
  have dc := subsetSumIntervalInsert cn a4 (by omega : C + v ≤ T - C + 1)
  have ky := subsetSumIntervalInsert cx dc (by omega : C + m ≤ T - C + v + 1)
  have ag : Covered (insert m (insert v m.properDivisors)) C (T + v + m - C) := by
    rwa [show T + v + m - C = T - C + v + m by omega]
  have p2 {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, e ≠ 1 ∧ d = v * e := by
    obtain ⟨e, he, b3⟩ := Q0.mp (List.mem_toFinset.mp hd)
    have jq := ZU.mp (f9 ▸ List.mem_toFinset.mpr he)
    exact ⟨e, jq.2, jq.1, b3.symm⟩
  have ak : Disjoint (insert m (insert v m.properDivisors)) ws.toFinset := by
    apply Q3.mpr
    intro d hd n6
    obtain ⟨e, _, he, rfl⟩ := p2 n6
    rcases QH.mp hd with af | hd
    · exact m9 ⟨e, af.symm⟩
    rcases QH.mp hd with m3 | hd
    · apply he
      apply mul_left_cancel₀ hv.ne'
      simpa only [mul_one] using m3
    · exact m9 ((Qh v e).trans (Nat.mem_properDivisors.mp hd).1)
  have dn : ws.Nodup := b6.map (mul_right_injective₀ hv.ne')
  have g9 : v * (G + 1) + 2 * C ≤ T + v + m + 1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have fe := cover_of_fresh_prefixGapBound ag dn ak (d8.scale v) g9
  have b4   : insert m (insert v m.properDivisors) ∪ ws.toFinset ⊆ n.properDivisors := by
    have v2 : m < n := by
      rw [hn]
      simpa only [mul_one] using Qf hq.one_lt hm
    have q9 : m ∣ n := hn ▸ Qh m q
    intro d hd
    rcases Zj.mp hd with hd | hd
    · rcases QH.mp hd with rfl | hd
      · exact Nat.mem_properDivisors.mpr ⟨q9, v2⟩
      rcases QH.mp hd with rfl | hd
      · refine Nat.mem_properDivisors.mpr ⟨QV v u, ?_⟩
        simpa only [one_mul] using Qx hu hv
      · obtain ⟨c8, b0⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨c8.trans q9, b0.trans v2⟩
    · obtain ⟨e, he, _, rfl⟩ := p2 hd
      obtain ⟨c8, b0⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [Q8 u v]
      exact Nat.mem_properDivisors.mpr ⟨Zy v c8, Qf b0 hv⟩
  have v0 : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu⟩
  have a5 : ds.sum + 1 = properSum u := by
    rw [← sum_toFinset_of_nodup b6, f9]
    exact Finset.sum_erase_add _ (λ d ↦ d) v0
  have h8 : ws.sum = v * ds.sum := by
    simpa only [List.map_id, ws, id_eq] using ZH ds id v
  have q0 : properSum n = T + v + m + ws.sum := by
    rw [show properSum n = T + v * properSum u + m from properSum_fresh_pow_step hq j7 a,
      ← a5, h8, Nat.mul_add, Nat.mul_one]
    ac_rfl
  change Covered n.properDivisors C (properSum n - C)
  rw [q0]
  exact cover_mono b4 fe

/-- Append the fresh prime first, then the old full number, then the
remaining scaled proper divisors. The three budgets persist at all powers. -/
theorem cover_coprime_prime_power_alternate {u q C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (j7 : ¬ q ∣ u) (hC : 0 < C)
    (d8 : GapUpTo u G) :
    let T := ∑ d ∈ u.properDivisors, d
    Covered u.properDivisors C (T - C) →
    q + 2 * C ≤ T + 1 →
    u + 2 * C ≤ T + q + 1 →
    q * G + 2 * C ≤ T + u + 1 →
    ∀ a : ℕ, Covered (u * q ^ a).properDivisors C ((∑ d ∈ (u * q ^ a).properDivisors, d) - C) := by
  intro T a4 i6 o3 q2
  have t8 : 1 < u := by
    by_contra! h
    have he : u = 1 := by omega
    have hT : T = 0 := by simp [T, he]
    have hp := hq.one_lt
    omega
  let ds := (u.properDivisors.erase 1).sort
  have v0 : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, t8⟩
  have hs : u.properDivisors.sort = 1 :: ds := by
    calc
      _ = (insert 1 (u.properDivisors.erase 1)).sort := by rw [Finset.insert_erase v0]
      _ = _ := by
        apply Finset.sort_insert (· ≤ ·)
        · intro d hd
          have f3 := (Nat.mem_properDivisors.mp ((ZU.mp hd).2)).1
          exact Zo f3 hu
        · simp
  have f9 : ds.toFinset = u.properDivisors.erase 1 := Finset.sort_toFinset _ _
  have f4 : PrefixGapBound (G + 1) ds := by
    have hg := d8.prefixGapBound_sort
    rw [hs] at hg
    exact hg.2
  let M (a : ℕ) := u * q ^ a
  let V (a : ℕ) := q ^ (a + 1)
  let S (a : ℕ) := properSum (M a)
  have o4 {x y : ℕ} (h : x + 2 * C ≤ y + 1) : q * x + 2 * C ≤ q * y + 1 := by
    have hm := Qb q (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Qs (2 * C - 1) hq.pos
    omega
  have bc   (a : ℕ) : Covered (M a).properDivisors C (S a - C) ∧
      V a + 2 * C ≤ S a + 1 ∧ M a + 2 * C ≤ S a + V a + 1 ∧
      V a * G + 2 * C ≤ S a + M a + 1 := by
    induction a with
    | zero => simpa [M, V, S, properSum, T] using ⟨a4, i6, o3, q2⟩
    | succ a ih =>
      obtain ⟨hc, h₁, h₂, h₃⟩ := ih
      have hm : M (a + 1) = q * M a := by unfold M; rw [pow_succ]; ac_rfl
      have hv : V (a + 1) = q * V a := by simp only [V, pow_succ']
      have hs : q * S a ≤ S (a + 1) := properSum_scale_le_fresh_pow hq j7 a
      refine ⟨cover_raise_fresh_pow_alternate (a := a) t8 hq j7
          (QD _ _) f9 f4 hc h₁ h₂ h₃, ?_, ?_, ?_⟩
      · rw [hv]
        exact (o4 h₁).trans (Qe hs 1)
      · rw [hm, hv]
        have hh := o4 h₂
        rw [Nat.mul_add] at hh
        exact hh.trans (Qe (Qe hs _) 1)
      · rw [hv, mul_assoc, hm]
        have hh := o4 h₃
        rw [Nat.mul_add] at hh
        exact hh.trans (Qe (Qe hs _) 1)
  intro a
  exact (bc a).1

end OddWeirdSubproblems

/-! Integer budgets for switching between two orders of adjacent divisor layers. -/

namespace OddWeirdSubproblems

/-- Sufficient conditions at the box minimum for either of the two central
interval lifts to apply at every later deficient prefix. -/
def FreshTwoCaseBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * Z + M * K ≤ M * R ∧
    Z + K ≤ (P + 1) * R ∧
    2 * r * G * Z + M * K ≤ M * (R + Z) ∧
    2 * r * G * base + (G + 1) * K ≤ R

instance (base P r C G M : ℕ) : Decidable (FreshTwoCaseBudget base P r C G M) := by
  unfold FreshTwoCaseBudget
  infer_instance

private theorem affine_mul_mono {base u a b c : ℕ}
    (hb : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have o1 : a ≤ b := (Qu hb).mp (ZK (QQ _ _) h)
  have b7 : c ≤ (b - a) * base := by
    have he := congrArg (· * base) (Qd o1)
    rw [Nat.add_mul] at he
    omega
  have y3 := b7.trans (Qb _ hu)
  have he := congrArg (· * u) (Qd o1)
  rw [Nat.add_mul] at he
  omega

theorem FreshTwoCaseBudget.alternatives {base u T P r C G M p : ℕ}
    (h : FreshTwoCaseBudget base P r C G M) (b7 : 0 < base) (d7 : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (jv : P ≤ p) (hT : T < u)
    (hM : M ∣ u - T) (a9 : (u - T) * p < 2 * r * u)
    (d6 : (P - 2 * r) * u < P * T) :
    (p * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (p + 1) * T + 1) ∨
    (p + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ T + p + 1 ∧
      p * G + 2 * C ≤ T + u + 1) := by
  let k := 2 * C - 1
  let R := (P - 2 * r) * u
  have t7 : 0 < P := by omega
  have o0 : 0 < u - T := by omega
  have cj : 0 < M := Zo hM o0
  have be : M ≤ u - T := Qk o0 hM
  have jw : M * p ≤ 2 * r * u := ((Qc p be).trans_lt a9).le
  have pr : k + 1 = 2 * C := by dsimp [k]; omega
  change 2 * r * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r)) ∧
    base * P + k * P ≤ (P + 1) * (base * (P - 2 * r)) ∧
    2 * r * G * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r) + base * P) ∧
    2 * r * G * base + (G + 1) * (k * P) ≤ base * (P - 2 * r) at h
  have ha : 2 * r * (u * P) + M * (k * P) ≤ M * R := by
    have hx : (2 * r * P) * base + M * (k * P) ≤ (M * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono b7 d7 hx
  have hb : u * P + k * P ≤ (P + 1) * R := by
    have hx : P * base + k * P ≤ ((P + 1) * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono b7 d7 hx
  have hc : 2 * r * G * (u * P) + M * (k * P) ≤ M * (R + P * u) := by
    have hx : (2 * r * G * P) * base + M * (k * P) ≤
        (M * (P - 2 * r + P)) * base := by
      simp only [Nat.mul_add, Nat.add_mul]
      simpa only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.2.1
    have hv := affine_mul_mono b7 d7 hx
    simpa only [R, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hv
  have hd : 2 * r * G * u + (G + 1) * (k * P) ≤ R := by
    apply affine_mul_mono b7 d7
    simpa only [Nat.mul_comm (P - 2 * r) base] using h.2.2.2
  have hR : R ≤ P * T := d6.le
  have jm  : p + k ≤ T := by
    apply (Qu (Qm cj t7)).mp
    calc
      (p + k) * (M * P) = (M * p) * P + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
      _ ≤ 2 * r * (u * P) + M * (k * P) := by
        simpa only [Nat.mul_assoc] using Qe (Qc P jw) _
      _ ≤ M * R := ha
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Qb M hR
  have m4    : u + k ≤ (p + 1) * T := by
    apply (Qu t7).mp
    rw [Nat.add_mul]
    calc
      _ ≤ (P + 1) * R := hb
      _ ≤ (P + 1) * (P * T) := Qb _ hR
      _ ≤ (p + 1) * T * P := by
        have hm := Qc (P * T) (Zf jv)
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
  by_cases c9 : p * G + k ≤ T
  · left
    omega
  · right
    have h8      : p * G + k ≤ T + u := by
      apply (Qu (Qm cj t7)).mp
      calc
        (p * G + k) * (M * P) = (M * p) * (G * P) + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
        _ ≤ 2 * r * G * (u * P) + M * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Qe (Qc (G * P) jw) _
        _ ≤ M * (R + P * u) := hc
        _ ≤ (T + u) * (M * P) := by
          simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Qb M (Qe hR (P * u))
    have pb    : G * (u - T + k) + k ≤ T := by
      apply (Qu t7).mp
      have pn : (u - T) * P + T * P = u * P := by rw [← Nat.add_mul, Qd hT.le]
      have nx : P * u - T * P ≤ 2 * r * u := by
        have a5 : R + 2 * r * u = P * u := by
          unfold R
          rw [← Nat.add_mul, Qd hP.le]
        have op : R ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
        exact Nat.sub_le_iff_le_add.mpr (by
          rw [← a5, QA]
          exact Nat.add_le_add_left op _)
      have he := Qb G nx
      have nw : (u - T) * P = P * u - T * P := by
        rw [Nat.mul_comm P u]
        omega
      rw [← nw] at he
      calc
        _ = G * ((u - T) * P) + (G + 1) * (k * P) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          ac_rfl
        _ ≤ 2 * r * G * u + (G + 1) * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Qe he ((G + 1) * (k * P))
        _ ≤ R := hd
        _ ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
    have oz : u - T + k < p := by
      by_contra! hm
      have hx := Qc G hm
      rw [Nat.mul_comm (u - T + k) G] at hx
      omega
    exact ⟨by omega, by omega, by omega⟩

open Finset

theorem FreshTwoCaseBudget.lift {base P r C G M u v p a : ℕ}
    (d2 : FreshTwoCaseBudget base P r C G M) (b7 : 0 < base) (d7 : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (m8 : P ≤ p)
    (hp : p.Prime) (i1 : ¬ p ∣ u) (c0 : u.Deficient)
    (i5 : u.Coprime v) (hA : (u * v).Abundant)
    (i7 : v.primeFactors.card ≤ r) (g0 : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (d8 : GapUpTo u G)
    (a4 : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  have a5 : (∑ d ∈ u.divisors, d) = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have w4 : 2 * u - (∑ d ∈ u.divisors, d) = u - T := by rw [a5]; omega
  obtain ⟨a9, d6⟩ :=
    freshPrimeBudget_of_coprime_completion c0 i5 hA hp.one_lt hP.le m8 i7 g0
  rw [w4] at a9 hM
  obtain ⟨hw, m4⟩ | ⟨i6, o3, q2⟩ :=
    d2.alternatives b7 d7 hC hP m8 c0 hM a9 d6
  · have g2 := cover_raise_coprime_prime_power_add (a := 0) (b7.trans_le d7) hp i1 hC
      (QD _ _) (Finset.sort_toFinset _ _) d8.prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at g2
    apply g2 a4 hw _ a
    change u + 2 * C ≤ T + p * T + 1
    calc
      _ ≤ (p + 1) * T + 1 := m4
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
  · exact cover_coprime_prime_power_alternate (b7.trans_le d7) hp i1 hC d8
      a4 i6 o3 q2 a

theorem cover_fresh_tail_of_twoCaseBudget {base P r C G M u : ℕ} {ys : Coordinates}
    (b7 : 0 < base) (m2 : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (d2 : FreshTwoCaseBudget base P r C G M)
    (hv : PrimeCoordinates ys) (a3 : TailFits P ys) (hr : ys.length ≤ r)
    (i5 : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (b1 : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (g3 : M ∣ ∑ d ∈ u.divisors, d) (t2 : M ∣ 2 * u)
    (f5 : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (d5 : DenseLowSums u.properDivisors C G)
    (a4 : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift b7 m2 hG (λ hx ↦ d2.lift b7 hx hC hP)
    hv a3 hr i5 hA b1 g3 t2 f5 d5 a4

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

def buildCentralCover (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 1024 ds
  let low := effectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

def centralCoverFromGrowth (fs : Coordinates) (growth : List ℕ) : CentralCoverData :=
  let ds := divisorsAtMost fs (min 1024 (number fs - 1))
  let seed := smallPrefix 1024 (sortDivisors 20 ds)
  let low := effectiveLow (subsetBits seed) seed.sum
  ⟨seed, growth, low, seed.sum - low⟩

theorem headRange_of_valid_core {ss : List Slot} {first stop : ℕ}
    (h : PrimeCoordinates (ss.map Slot.minimum) → HeadRangeClosed ss 0 first stop) :
    HeadRangeClosed ss 0 first stop := by
  intro q a2 f7 hp ho xs ys a1 b8 hw b2
  have hc := minimum_valid a1.1 (primeCoordinates_left b8)
  have gq : PrimeCoordinates (ss.map Slot.minimum) := by
    change PrimeCoordinates ((ss ++ [(⟨q, 1, false⟩ : Slot)]).map Slot.minimum) at hc
    rw [List.map_append] at hc
    exact primeCoordinates_left hc
  exact h gq q a2 f7 hp ho xs ys a1 b8 hw b2

def liftedSweepStep (b : Box) (first stop h shift p e a : ℕ) (data : CentralCoverData) : Bool :=
  let fs := b.minimum
  let n := number fs
  let s := divisorSum fs
  let slope := 2 * n - s + h
  liftCoverOk fs p e a data &&
    decide (s ≤ 2 * n ∧ (h = 0 ∨ (h ∣ n ∧ h < n)) ∧
      (shift = 0 ∨ shift = n) ∧
      s ≤ s - n - data.low + shift + slope * first ∧
      data.low + shift + slope * (stop - 1) ≤ s)

theorem liftedSweepStep_closes {b : Box} {first stop h shift p e a : ℕ} {data : CentralCoverData}
    (d0 : (p, e) ∈ b.minimum) (a6 : liftedSweepStep b first stop h shift p e a data = true) :
    HeadRangeClosed b.slots 0 first stop := by
  simp only [liftedSweepStep, Bool.and_eq_true, decide_eq_true_eq] at a6
  apply headRange_of_valid_core
  intro hv
  exact headRange_squarefree rfl rfl a6.2.1 a6.2.2.1 a6.2.2.2.1
    (liftCoverOk_sound hv d0 a6.1) a6.2.2.2.2.1 a6.2.2.2.2.2

def readCentralCover (guided : Bool) (fs : Coordinates) (input : List ℕ) :
    Option (CentralCoverData × List ℕ) :=
  if guided then do
    let (growth, tail) ← decodeRankDivisors fs input
    pure (centralCoverFromGrowth fs growth, tail)
  else some (buildCentralCover fs, input)

private def certifiedLiftedAction (b : Box) (first top selector : ℕ) (data : List ℕ) :
    Option (ℕ × List ℕ) := do
  let (slot, rest) ← readVarNat 64 data
  let (gap, rest) ← readVarNat 64 rest
  let (p, e) ← b.minimum[slot / 8]?
  let base := (p, slot % 8) :: b.minimum.erase (p, e)
  let (cert, rest) ← readCentralCover (decide (32 ≤ selector)) base rest
  let j := (selector % 32) / 2
  let h := if j < 2 then j else (b.slots[j - 2]?.map Slot.prime).getD 0
  let shift := (selector % 2) * number b.minimum
  let stop := min top (first + gap)
  if liftedSweepStep b first stop h shift p e (slot % 8) cert then some (stop, rest) else none

private theorem certifiedLiftedAction_sound {b : Box} {first top selector stop : ℕ} {data tail : List ℕ}
    (hc : certifiedLiftedAction b first top selector data = some (stop, tail)) :
    HeadRangeClosed b.slots 0 first stop := by
  unfold certifiedLiftedAction at hc
  obtain ⟨⟨slot, rest⟩, _, hc⟩ := Qa.mp hc
  dsimp only at hc
  obtain ⟨⟨gap, rest'⟩, _, hc⟩ := Qa.mp hc
  dsimp only at hc
  obtain ⟨⟨p, e⟩, k2, hc⟩ := Qa.mp hc
  dsimp only at hc
  obtain ⟨⟨cert, rest''⟩, _, hc⟩ := Qa.mp hc
  dsimp only at hc
  have hm := List.mem_of_getElem? k2
  generalize a6 : liftedSweepStep b first (min top (first + gap)) _ _ p e (slot % 8) cert = ok at hc
  cases ok
  · contradiction
  · have he : min top (first + gap) = stop := by simpa using congrArg (Option.map Prod.fst) hc
    exact he ▸ liftedSweepStep_closes hm a6

def liftedSweep : SweepVerifier where
  run b first top data := do
    let (tag, rest) ← readVarNat 64 data
    if tag < 32 then (SweepVerifier.ofActions decodeStreamAction).run b first top data
    else certifiedLiftedAction b first top (tag - 32) rest
  sound := by
    intro b first top data stop tail h
    obtain ⟨⟨tag, rest⟩, _, h⟩ := Qa.mp h
    dsimp only at h
    split at h
    · exact (SweepVerifier.ofActions decodeStreamAction).sound h
    · exact certifiedLiftedAction_sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- The modulus carried by the minimum prefix and the divisor sums at its
fixed exponents. -/
def paletteModulus (b : Box) : ℕ :=
  Nat.gcd (2 * number b.minimum)
    ((b.slots.filter Slot.fixed).map λ s ↦ powerSum s.prime s.exponent).prod

theorem fixedPowerSum_prod_dvd {ss : List Slot} {xs : Coordinates}
    (a8 : List.Forall₂ Slot.Fits ss xs) :
    ((ss.filter Slot.fixed).map λ s ↦ powerSum s.prime s.exponent).prod ∣ divisorSum xs := by
  induction a8 with
  | nil => simp [divisorSum]
  | @cons s x ss xs hs _ ih =>
    cases hf : s.fixed
    · simpa [List.filter_cons, hf, divisorSum] using
        QJ ih (powerSum x.1 x.2)
    · have a5 : powerSum s.prime s.exponent = powerSum x.1 x.2 := by
        rw [hs.2.1, hs.2.2.2 hf]
      simpa [List.filter_cons, hf, a5, divisorSum] using
        Q9 (dvd_rfl : powerSum x.1 x.2 ∣ powerSum x.1 x.2) ih

/-- The modulus survives all admissible exponent increases, and adjoining
any tail preserves both divisibilities. -/
theorem paletteModulus_dvd_append {b : Box} {xs : Coordinates}
    (a8 : List.Forall₂ Slot.Fits b.slots xs) (tail : Coordinates) :
    paletteModulus b ∣ 2 * number (xs ++ tail) ∧
      paletteModulus b ∣ divisorSum (xs ++ tail) := by
  constructor
  · have g0 : number b.minimum ∣ number xs := minimum_dvd a8
    have hg : paletteModulus b ∣ 2 * number b.minimum := QR _ _
    rw [number_append]
    exact hg.trans (QK 2 (Qp g0 _))
  · have hg : paletteModulus b ∣
        ((b.slots.filter Slot.fixed).map λ s ↦ powerSum s.prime s.exponent).prod :=
      Zd _ _
    rw [divisorSum_append]
    exact Qp (hg.trans (fixedPowerSum_prod_dvd a8)) _

theorem paletteModulus_dvd_of_matches {b : Box} {xs ys : Coordinates}
    (a1 : b.Matches xs ys) :
    paletteModulus b ∣ 2 * number (xs ++ ys) ∧
      paletteModulus b ∣ divisorSum (xs ++ ys) :=
  paletteModulus_dvd_append a1.1 ys

/-- In particular, the fixed modulus persists at each intermediate prefix
formed by adjoining the first \(j\) coordinates of the fresh tail. -/
theorem paletteModulus_dvd_take {b : Box} {xs ys : Coordinates}
    (a1 : b.Matches xs ys) (j : ℕ) :
    paletteModulus b ∣ 2 * number (xs ++ ys.take j) ∧
      paletteModulus b ∣ divisorSum (xs ++ ys.take j) :=
  paletteModulus_dvd_append a1.1 (ys.take j)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact λ q hq hd ↦ (hq.ne_one (Zs.mp hd)).elim
  | @cons s x ss xs hx a3 ih =>
    obtain ⟨hq, he, d7, h9⟩ := hx
    obtain ⟨k, hk, e4, f6⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Qm (Q1 (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, e4]
      rw [← he, ← QN d7, ZP]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have p6 : extra = 0 := by dsimp [extra]; rw [h9 hf]; simp
            rw [p6, pow_zero] at h
            exact (hp.ne_one (Zs.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (QS hs).mp (hp.dvd_of_dvd_pow h) with h | f0
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, f0.symm⟩
      · obtain ⟨t, ht, y7, b3⟩ := f6 p hp h
        exact ⟨t, Qg _ ht, y7, b3⟩

private theorem coprime_coordinate_concat {xs ys : Coordinates} (hv : PrimeCoordinates (xs ++ ys)) :
    (number xs).Coprime (number ys) := by
  apply QE.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Q0.mp hz
  have s5 := hv.1 y (Qn _ hy)
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  exact coprime_coordinateProduct s5
    (primeCoordinates_left hv).1 (λ x hx ↦
      ((Qr.mp hv.2).2.2 x hx y hy).ne.symm)

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

def paletteBudgetsOkAt (useAlternate : Bool) (b : Box) (M G : ℕ) (data : CentralCoverData) : Bool :=
  let fs := b.minimum
  let n := number fs
  let T := divisorSum fs - n
  let C := data.low
  lowDensityOk data.seed C G && lowModulusOk data.seed C M &&
    decide (0 < C ∧ 0 < G ∧ C ≤ n ∧ 2 * C ≤ T) &&
    b.slots.all (λ s ↦ s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * C ≤ divisorSum (fs.erase s.minimum) + 1)) &&
    decide (b.remaining = 0 ∨ (2 * b.remaining < b.next ∧
      (FreshIntervalBudget n b.next b.remaining C G M ∨
        (useAlternate = true ∧ FreshTwoCaseBudget n b.next b.remaining C G M))))

def paletteBudgetsOkWith (useAlternate : Bool) (b : Box) (G : ℕ)
    (data : CentralCoverData) : Bool :=
  paletteBudgetsOkAt useAlternate b (paletteModulus b) G data

/-- Central coverage, low subset sums, and the arithmetic budgets exclude
every weird completion of the box. -/
theorem paletteBudgetsOkAt_excludes {useAlternate : Bool} {b : Box} {M G : ℕ}
    {data : CentralCoverData} {Q : Coordinates → Prop}
    (hM : ∀ {xs}, List.Forall₂ Slot.Fits b.slots xs → Q xs → ∀ ys,
      M ∣ 2 * number (xs ++ ys) ∧ M ∣ divisorSum (xs ++ ys))
    (c6    : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (a6 : paletteBudgetsOkAt useAlternate b M G data = true) :
    ∀ xs ys, b.Matches xs ys → Q xs → PrimeCoordinates (xs ++ ys) →
      (number (xs ++ ys)).Weird → (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) →
      False := by
  intro xs ys a1 hQ hv hw b1
  have i0 := primeCoordinates_left hv
  have p7 : PrimeCoordinates ys :=
    ⟨λ y hy ↦ hv.1 y (Qn _ hy), (Qr.mp hv.2).2.1⟩
  have b7 := minimum_valid a1.1 i0
  let n := number b.minimum
  let C := data.low
  let u := number xs
  simp only [paletteBudgetsOkAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at a6
  obtain ⟨⟨⟨⟨d5, i9⟩, hc, hg, hcn, hcT⟩, e3⟩, a3⟩ := a6
  obtain ⟨r3, x8, u5⟩ := c6 b7
  have w0 := properSum_of_validCoordinates b7
  have n9 : DenseLowSums n.properDivisors C G := (lowDensityOk_sound x8 d5).mono u5
  have ai : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x := by
    intro x hx aj
    obtain ⟨t, ht, hs⟩ := lowModulusOk_sound x8 i9 x hx aj
    exact ⟨t, ht.trans u5, hs⟩
  have hn : 0 < n := number_pos b7.1
  have hu : 0 < u := number_pos i0.1
  obtain ⟨k, hk, b3, f6⟩ := number_of_fits_mul a1.1
  have y9 : u = n * k := b3
  have er : n ∣ u := ⟨k, y9⟩
  have fp : n ≤ u := Qk hu er
  have b4 := properDivisors_subset_of_dvd hu er
  have j9        (q : ℕ) (hp : q.Prime) (hd : q ∣ k) :
      q ∣ n ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, h9, f0⟩ := f6 q hp hd
    obtain ⟨he, d2⟩ := (e3 s hs).resolve_left (by simp [h9])
    have dz : (q, s.exponent) ∈ b.minimum := by
      exact Q0.mpr ⟨s, hs, by simp [Slot.minimum, f0]⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨f4, hq, e5, e4⟩ := erase_coordinate b7 dz
    have u8 : PrimeCoordinates rest := f4
    have q8 : ¬ q ∣ number rest := e5
    have v1 : n = number rest * q ^ s.exponent := e4
    have hc : ordCompl[q] n = number rest := by
      rw [v1, Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq q8]
    constructor
    · have c8 : q ^ s.exponent ∣ n := by
        rw [v1]
        exact QV _ _
      exact (ZF q he.ne').trans c8
    · rw [hc, ← divisorSum_eq u8]
      simpa only [Slot.minimum, f0] using d2
  have n8 : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [y9]
    exact cover_mul_existing_prime_factors hn hk hg (w0.symm ▸ hcT)
      (w0.symm ▸ r3) n9 j9
  rw [number_append] at hw b1
  have f8    : Covered (u * number ys).properDivisors C
      ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
    rcases a3 with p6 | ⟨hf, hb⟩
    · have he : ys = [] := Q6.mp (a1.2.2.trans p6)
      simpa [he, number] using n8
    · have bw := hM a1.1 hQ []
      simp only [Z6] at bw
      have g3 : M ∣ ∑ d ∈ u.divisors, d := by rw [← divisorSum_eq i0]; exact bw.2
      have js := (w0.symm ▸ hcT).trans (Qq b4)
      rcases hb with hb | ⟨_, hb⟩
      · exact cover_fresh_tail hn fp hc hg hf hb p7 a1.2.1 a1.2.2.le
          (coprime_coordinate_concat hv) hw.1 b1 g3 bw.1 js (n9.mono b4) n8
      · exact cover_fresh_tail_of_twoCaseBudget hn fp hc hg hf hb p7 a1.2.1
          a1.2.2.le (coprime_coordinate_concat hv) hw.1 b1 g3 bw.1
          js (n9.mono b4) n8
  have e6 : n ∣ u * number ys := er.trans (Qh _ _)
  have ax := properDivisors_subset_of_dvd hw.1.pos e6
  have hs : divisorSum (xs ++ ys) = ∑ d ∈ (u * number ys).divisors, d := by
    rw [divisorSum_eq hv, number_append]
  have hm := hM a1.1 hQ ys
  rw [number_append, hs] at hm
  apply hw.2
  apply pseudoperfect_of_central_and_modulus hw.1
    (hcn.trans (Qk hw.1.pos e6)) f8 _ hm.1 hm.2
  intro x hx aj
  obtain ⟨t, ht, hs⟩ := ai x hx aj
  exact ⟨t, ht.trans ax, hs⟩

theorem paletteBudgetsOkWith_closes {useAlternate : Bool} {b : Box} {G : ℕ} {data : CentralCoverData}
    (c6    : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (a6 : paletteBudgetsOkWith useAlternate b G data = true) : b.Closed := by
  intro xs ys hm hv hw hp
  exact paletteBudgetsOkAt_excludes (Q := λ _ ↦ True)
    (λ a8 _ ys ↦ paletteModulus_dvd_append a8 ys) c6 a6 xs ys hm trivial hv hw hp

def paletteBudgetsOk : Box → ℕ → CentralCoverData → Bool :=
  paletteBudgetsOkWith false

theorem paletteBudgetsOk_closes {b : Box} {G : ℕ} {data : CentralCoverData}
    (c6    : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (a6 : paletteBudgetsOk b G data = true) : b.Closed :=
  paletteBudgetsOkWith_closes c6 a6

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (a6 : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at a6
  obtain ⟨e1, g6⟩ := divisorListOk_sound a6.1.1.1
  refine ⟨(QB.mp e1).1, ?_⟩
  intro x hx
  exact g6 (List.mem_toFinset.mpr (QC _ (List.mem_toFinset.mp hx)))

def paletteWithOk (b : Box) (G : ℕ) (data : CentralCoverData) : Bool :=
  data.ok (number b.minimum) (divisorSum b.minimum - number b.minimum) && paletteBudgetsOk b G data

theorem paletteWithOk_closes {b : Box} {G : ℕ} {data : CentralCoverData}
    (a6 : paletteWithOk b G data = true) : b.Closed := by
  obtain ⟨c6, c7⟩ := Zt.mp a6
  apply paletteBudgetsOk_closes _ c7
  intro hv
  exact ⟨CentralCoverData.sound (properSum_of_validCoordinates hv) c6, CentralCoverData.seed_sound c6⟩

def paletteLiftOk (b : Box) (G p e a : ℕ) (data : CentralCoverData) : Bool :=
  liftCoverOk b.minimum p e a data && paletteBudgetsOk b G data

theorem paletteLiftOk_closes {b : Box} {G p e a : ℕ} {data : CentralCoverData}
    (d0 : (p, e) ∈ b.minimum) (a6 : paletteLiftOk b G p e a data = true) : b.Closed := by
  obtain ⟨c6, c7⟩ := Zt.mp a6
  apply paletteBudgetsOk_closes _ c7
  intro hv
  have hc := liftCoverOk_sound hv d0 c6
  simp only [liftCoverOk, Bool.and_eq_true, decide_eq_true_eq] at c6
  obtain ⟨_, _, _, b3⟩ := erase_coordinate hv d0
  obtain ⟨x8, b4⟩ := CentralCoverData.seed_sound c6.1
  have f3 : number (b.minimum.erase (p, e)) * p ^ a ∣ number b.minimum := by
    rw [b3]
    exact QK _ (Zq p c6.2.1)
  exact ⟨hc, x8, b4.trans (properDivisors_subset_of_dvd (number_pos hv.1) f3)⟩

def paletteOk (b : Box) (G : ℕ) : Bool := paletteWithOk b G (buildCentralCover b.minimum)

theorem paletteOk_closes {b : Box} {G : ℕ} (h : paletteOk b G = true) : b.Closed :=
  paletteWithOk_closes h

end OddWeirdSubproblems

/-! Build a central interval from a short prefix of a box's known factors. -/

namespace OddWeirdSubproblems

open Finset

/-- At each known prime, check the two inequalities for lifting the cover
to all powers of that prime. -/
def knownTailLiftOk (C G : ℕ) (pre : Coordinates) : Coordinates → Bool
  | [] => true
  | (p, e) :: ys =>
    let m := number pre
    let T := divisorSum pre - m
    decide (p * G + 2 * C ≤ T + 1 ∧ m + 2 * C ≤ (p + 1) * T + 1) &&
      knownTailLiftOk C G (pre ++ [(p, e)]) ys

theorem knownTailLiftOk_sound {pre ys : Coordinates} {C G : ℕ}
    (hv : PrimeCoordinates (pre ++ ys)) (hC : 0 < C) (hG : 0 < G)
    (f5 : 2 * C ≤ ∑ d ∈ (number pre).properDivisors, d)
    (d5 : DenseLowSums (number pre).properDivisors C G)
    (g1       : Covered (number pre).properDivisors C
      ((∑ d ∈ (number pre).properDivisors, d) - C))
    (a6 : knownTailLiftOk C G pre ys = true) :
    Covered (number (pre ++ ys)).properDivisors C
      ((∑ d ∈ (number (pre ++ ys)).properDivisors, d) - C) := by
  induction ys generalizing pre with
  | nil => simpa only [Z6] using g1
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    let m := number pre
    let T := ∑ d ∈ m.properDivisors, d
    let new := pre ++ [(p, e)]
    have k6 := primeCoordinates_left hv
    have hm : 0 < m := number_pos k6.1
    have hp : p.Prime := hv.1 (p, e) (Qn _ (by simp))
    have e5 : ¬ p ∣ m := by
      apply hp.coprime_iff_not_dvd.mp
      exact coprime_coordinateProduct hp k6.1 λ x hx ↦
        ((Qr.mp hv.2).2.2 x hx (p, e) (by simp)).ne.symm
    have hT : T = divisorSum pre - m := properSum_of_validCoordinates k6
    simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq] at a6
    have t4 := cover_raise_coprime_prime_power_add (a := 0) hm hp e5 hC
      (QD _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG f5 g1 d5).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at t4
    have hs : p * G + 2 * C ≤ T + 1 := by rw [hT]; exact a6.1.1
    have hl : m + 2 * C ≤ T + p * T + 1 := by
      rw [hT]
      simpa only [Nat.add_mul, Nat.one_mul, QA (p * _)] using a6.1.2
    have b3 : number new = m * p ^ e := by
      rw [number_append, number_cons, show number [] = 1 from rfl, Nat.mul_one]
    have m3 : PrimeCoordinates (new ++ ys) := by
      simpa only [new, List.append_assoc, QO] using hv
    have af : 0 < number new := number_pos (primeCoordinates_left m3).1
    have b4 := properDivisors_subset_of_dvd af (b3.symm ▸ Qh m (p ^ e))
    have y3 := ih m3 (f5.trans (Qq b4)) (d5.mono b4)
      (b3.symm ▸ t4 g1 hs hl e) a6.2
    simpa only [new, List.append_assoc, QO] using y3

def prefixPaletteOkWith (useAlternate : Bool) (b : Box) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
  decide (2 * data.low ≤ divisorSum pre - number pre) &&
  knownTailLiftOk data.low G pre (b.minimum.drop k) &&
  paletteBudgetsOkWith useAlternate b G data


theorem prefixCoverFromData {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data c6 f5 hC hG d5 a3
  let ys := b.minimum.drop k
  have b3 : pre ++ ys = b.minimum := Zp k _
  have m3 : PrimeCoordinates (pre ++ ys) := b3.symm ▸ hv
  have k6 := primeCoordinates_left m3
  have a5 := properSum_of_validCoordinates k6
  have g1 := CentralCoverData.sound a5 c6
  have ⟨b6, b4⟩ := CentralCoverData.seed_sound c6
  have g5 := (lowDensityOk_sound b6 d5).mono b4
  have hc := knownTailLiftOk_sound m3 hC hG
    (a5.symm ▸ f5) g5 (a5.symm ▸ g1) a3
  have c8 : number pre ∣ number b.minimum := by
    rw [← b3, number_append]
    exact Qh _ _
  rw [b3, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, b6, b4.trans (properDivisors_subset_of_dvd (number_pos hv.1) c8)⟩

theorem prefixPaletteOkWith_closes {useAlternate : Bool} {b : Box} {G k : ℕ}
    (a6 : prefixPaletteOkWith useAlternate b G k = true) : b.Closed := by
  simp only [prefixPaletteOkWith, Bool.and_eq_true, decide_eq_true_eq] at a6
  obtain ⟨⟨⟨c6, f5⟩, a3⟩, d2⟩ := a6
  apply paletteBudgetsOkWith_closes _ d2
  intro hv
  have j0 := d2
  simp only [paletteBudgetsOkWith, paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at j0
  exact prefixCoverFromData hv c6 f5 j0.1.1.2.1 j0.1.1.2.2.1 j0.1.1.1.1 a3

def prefixPaletteOk : Box → ℕ → ℕ → Bool := prefixPaletteOkWith false

theorem prefixPaletteOk_closes {b : Box} {G k : ℕ} (a6 : prefixPaletteOk b G k = true) :
    b.Closed := prefixPaletteOkWith_closes a6

end OddWeirdSubproblems

/-! Check a squarefree prime interval using a central cover rebuilt from a short factor prefix. -/

namespace OddWeirdSubproblems

def prefixSweepOk (b : Box) (first stop G k h shift : ℕ) : Bool :=
  let fs := b.minimum
  let pre := fs.take k
  let data := buildCentralCover pre
  let n := number fs
  let s := divisorSum fs
  let slope := 2 * n - s + h
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    knownTailLiftOk data.low G pre (fs.drop k) &&
    decide (2 * data.low ≤ divisorSum pre - number pre ∧ 0 < data.low ∧ 0 < G ∧
      s ≤ 2 * n ∧ (h = 0 ∨ (h ∣ n ∧ h < n)) ∧ (shift = 0 ∨ shift = n) ∧
      s ≤ s - n - data.low + shift + slope * first ∧
      data.low + shift + slope * (stop - 1) ≤ s)

theorem prefixSweepOk_closes {b : Box} {first stop G k h shift : ℕ}
    (a6 : prefixSweepOk b first stop G k h shift = true) : HeadRangeClosed b.slots 0 first stop := by
  simp only [prefixSweepOk, Bool.and_eq_true, decide_eq_true_eq] at a6
  obtain ⟨⟨⟨c6, g5⟩, a3⟩, g9, hC, hG, hs, hh, hshift, i6, x7⟩ := a6
  apply headRange_of_valid_core
  intro hv
  have a4 := (prefixCoverFromData hv c6 g9 hC hG g5 a3).1
  exact headRange_squarefree rfl rfl hs hh hshift a4 i6 x7

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

/-- The large picked divisors and the small bitset seed are listed in
increasing order. The optional shift may lie on either side of the seed. -/
def pointBitsOk (n s : ℕ) (seed picks : List ℕ) (shift : ℕ) : Bool :=
  let used := 2 * n + picks.sum + shift
  divisorListOk n (seed ++ picks) &&
    (decide (shift = 0) ||
      (decide (shift ∣ n ∧ shift < n) && !(seed ++ picks).contains shift)) &&
    decide (used ≤ s) && (subsetBits seed).testBit (s - used)

theorem pointBitsOk_closes {b : Box} {seed picks : List ℕ} {shift : ℕ}
    (h : pointBitsOk (number b.minimum) (divisorSum b.minimum) seed picks shift = true) :
    b.Closed := by
  simp only [pointBitsOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨f3, hshift⟩, d2⟩, hbits⟩ := h
  obtain ⟨b6, b4⟩ := divisorListOk_sound f3
  obtain ⟨g6, ej, hd⟩ := QB.mp b6
  obtain ⟨t, ht, a5⟩ := testBit_subsetBits g6 hbits
  have gf : t ⊆ (number b.minimum).properDivisors := by
    intro d z0
    exact b4 (List.mem_toFinset.mpr (QC _ (List.mem_toFinset.mp (ht z0))))
  have gu : picks.toFinset ⊆ (number b.minimum).properDivisors := by
    intro d z0
    exact b4 (List.mem_toFinset.mpr (Qn _ (List.mem_toFinset.mp z0)))
  have iu : Disjoint t picks.toFinset := by
    refine Q3.mpr (λ d ny ff ↦ ?_)
    exact hd d (List.mem_toFinset.mp (ht ny)) d (List.mem_toFinset.mp ff) rfl
  let u := t ∪ picks.toFinset
  have bk : u ⊆ (number b.minimum).properDivisors := Z3 gf gu
  have pa : ∑ d ∈ u, d = (∑ d ∈ t, d) + picks.sum := by
    dsimp [u]
    rw [Zh iu, sum_toFinset_of_nodup ej]
  have close (v : Finset ℕ) (hv : v ⊆ (number b.minimum).properDivisors)
      (hs : divisorSum b.minimum = 2 * number b.minimum + ∑ d ∈ v, d) : b.Closed := by
    apply close_minimum_witness (ds := v.toList) (Finset.nodup_toList v)
    · intro d hm
      exact Nat.mem_properDivisors.mp (hv (Finset.mem_toList.mp hm))
    · simpa only [Finset.sum_toList] using hs
  rcases hshift with rfl | ⟨b2, e5⟩
  · apply close u bk
    omega
  · have q8 : shift ∉ u := by
      intro hm
      have am : shift ∉ seed ++ picks := by simpa using e5
      rcases Zj.mp hm with ml | mz
      · exact am (QC _ (List.mem_toFinset.mp (ht ml)))
      · exact am (Qn _ (List.mem_toFinset.mp mz))
    apply close (insert shift u) (Zm (Nat.mem_properDivisors.mpr b2) bk)
    rw [QF q8]
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def pivotPosition (xs : Coordinates) : ℕ :=
  ((xs.zipIdx).foldl (λ (largest, best) ((_, e), i) ↦
    if largest < e then (e, i) else (largest, best)) (0, 0)).2

def reconstructLargePicks (fs : Coordinates) (p e : ℕ) :
    List ℕ → ℕ → ℕ → List ℕ × ℕ
  | [], _, target => ([], target)
  | rank :: ranks, cap, target =>
    let base := divisorOfRank rank fs
    let exponent := cappedExponent p (min cap target / base) e
    let d := base * p ^ exponent
    let (ds, remainder) := reconstructLargePicks fs p e ranks (d - 1) (target - d)
    (d :: ds, remainder)

def guidedPointWitness (b : Box) (slot h : ℕ) (ranks : List ℕ) : List ℕ :=
  let fs := b.minimum
  let rest := fs.eraseIdx slot
  let k := pivotPosition rest
  let (p, e) := rest[k]?.getD (1, 0)
  let shift := (fs[slot]?.map Prod.fst).getD 0 * h
  let target := divisorSum fs - 2 * number fs - shift
  let (ds, small) := reconstructLargePicks (rest.eraseIdx k) p e ranks (number rest) target
  let short := smallPrefix 1024 (sortDivisors 20 (divisorsAtMost rest 1024))
  let seed := bitWitness short small
  sortDivisors 20 (if shift = 0 then ds ++ seed else shift :: (ds ++ seed))

theorem guidedPointWitness_closes {b : Box} {slot h : ℕ} {ranks : List ℕ}
    (a6  : witnessOk (number b.minimum) (divisorSum b.minimum)
      (guidedPointWitness b slot h ranks) = true) : b.Closed :=
  witnessOk_closes a6

def decodeGuidedPoint (b : Box) (data : List ℕ) : Option (List ℕ × List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  let i := tag / 8
  let j := tag % 8
  let fs := b.minimum
  let h := if j < 2 then j else ((fs.eraseIdx i)[j - 2]?.map Prod.fst).getD 0
  let (ranks, rest) ← readLengthPrefixed rest
  pure (guidedPointWitness b i h ranks, rest)

def guidedBitPointOk (b : Box) (slot h : ℕ) (ranks : List ℕ) : Bool :=
  let fs := b.minimum
  let rest := fs.eraseIdx slot
  let k := pivotPosition rest
  let (p, e) := rest[k]?.getD (1, 0)
  let shift := (fs[slot]?.map Prod.fst).getD 0 * h
  let target := divisorSum fs - 2 * number fs - shift
  let (ds, _) := reconstructLargePicks (rest.eraseIdx k) p e ranks (number rest) target
  let seed := smallPrefix 1024 (sortDivisors 20 (divisorsAtMost rest 1024))
  pointBitsOk (number fs) (divisorSum fs) seed ds.reverse shift

def verifyGuidedBitPoint (b : Box) (data : List ℕ) : Option (List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  let i := tag / 8
  let j := tag % 8
  let fs := b.minimum
  let h := if j < 2 then j else ((fs.eraseIdx i)[j - 2]?.map Prod.fst).getD 0
  let (ranks, rest) ← readLengthPrefixed rest
  if guidedBitPointOk b i h ranks then some rest else none

def guidedBitPoint : PointReplay where
  verify := verifyGuidedBitPoint
  sound := by
    intro b data tail h
    unfold verifyGuidedBitPoint at h
    obtain ⟨⟨tag, rest⟩, _, h⟩ := Qa.mp h
    dsimp only at h
    obtain ⟨⟨ranks, rest'⟩, _, h⟩ := Qa.mp h
    dsimp only at h
    generalize a6 : guidedBitPointOk b (tag / 8) _ ranks = ok at h
    cases ok
    · contradiction
    · exact pointBitsOk_closes (by simpa only [guidedBitPointOk] using a6)

/-- Use a direct rank hint for the larger cofactors and the single-byte
cofactor hint for the smaller ones. Both cases use the same witness checks. -/
def hybridPoint : PointReplay where
  verify b data := match data with
    | [] => none
    | tag :: rest =>
      if 64 ≤ tag then guidedBitPoint.verify b ((tag - 64) :: rest)
      else (PointReplay.ofDivisors decodePoint).verify b data
  sound := by
    intro b data tail h
    cases data with
    | nil => contradiction
    | cons tag rest =>
      dsimp only at h
      split at h
      · exact guidedBitPoint.sound h
      · exact (PointReplay.ofDivisors decodePoint).sound h

end OddWeirdSubproblems

/-! Input codecs for the bounded stream replay. -/

namespace OddWeirdSubproblems

private def rankedBoundedPoint : PointReplay :=
  PointReplay.ofDivisors λ b data ↦ do
    let (count, tail) ← readVarNat 64 data
    if count = 0 then decodeRankDivisors b.minimum tail else readNatList count tail

private def verifyBoundedPoint (b : Box) (data : List ℕ) : Option (List ℕ) :=
  match data with
  | 0 :: 0 :: rest => guidedBitPoint.verify b rest
  | _ => rankedBoundedPoint.verify b data

def boundedPoint : PointReplay where
  verify := verifyBoundedPoint
  sound := by
    intro b data tail h
    unfold verifyBoundedPoint at h
    split at h
    · exact guidedBitPoint.sound h
    · exact rankedBoundedPoint.sound h

private def decodeBoundedSweepAction : SweepReader := λ b first _ data ↦
  match data with
  | 5 :: tail => do
    let (ds, rest) ← decodeRankDivisors (b.minimum ++ [(first, 1)]) tail
    pure (.point ds, rest)
  | _ => decodeSweepAction data

private def literalBoundedSweep : SweepVerifier :=
  SweepVerifier.ofActions decodeBoundedSweepAction

private def sweepCoreShift (b : Box) (tag : ℕ) : ℕ :=
  if tag = 1 then number b.minimum else 0

private def verifyPrefixSweep (b : Box) (first : ℕ) (data : List ℕ) :
    Option (ℕ × List ℕ) := do
  let (params, rest) ← readNatList 5 data
  let [stop, G, k, h, j] := params | none
  if prefixSweepOk b first stop G k h (sweepCoreShift b j) then some (stop, rest) else none

private theorem verifyPrefixSweep_sound {b : Box} {first stop : ℕ} {data tail : List ℕ}
    (h : verifyPrefixSweep b first data = some (stop, tail)) : HeadRangeClosed b.slots 0 first stop := by
  unfold verifyPrefixSweep at h
  obtain ⟨⟨params, rest⟩, _, h⟩ := Qa.mp h
  dsimp only at h
  split at h
  · split at h
    · have he := congrArg Prod.fst (Option.some.inj h)
      dsimp only at he
      subst stop
      exact prefixSweepOk_closes ‹_›
    · contradiction
  · contradiction

def boundedSweep : SweepVerifier where
  run b first top data :=
    if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
    else literalBoundedSweep.run b first top data
  sound := by
    intro b first top data stop tail h
    change (if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
      else literalBoundedSweep.run b first top data) = some (stop, tail) at h
    split at h
    · exact verifyPrefixSweep_sound h
    · exact literalBoundedSweep.sound h

def boundedPalettePruningWith (useAlternate : Bool) : BranchPruning where
  verify b data := do
    let (G, rest) ← readVarNat 64 data
    if G = 0 then some (false, rest)
    else do
      let (k, rest) ← readVarNat 64 rest
      if prefixPaletteOkWith useAlternate b G k then some (true, rest) else none
  sound := by
    intro b data tail h
    obtain ⟨⟨G, rest⟩, _, h⟩ := Qa.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨⟨k, input⟩, _, h⟩ := Qa.mp h
      dsimp only at h
      split at h
      · exact prefixPaletteOkWith_closes ‹_›
      · contradiction

inductive ClosedBelowCuts (B : ℕ) : List Box → Prop
  | nil : ClosedBelowCuts B []
  | cons {b : Box} {bs : List Box} :
      b.ClosedBelow B → ClosedBelowCuts B bs → ClosedBelowCuts B (b :: bs)

theorem ClosedBelowCuts.closedOfMem {B : ℕ} {cuts : List Box} (c5 : ClosedBelowCuts B cuts)
    {b : Box} (hb : b ∈ cuts) : b.ClosedBelow B := by
  induction c5 with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases Q2.mp hb with rfl | hb
    · exact hd
    · exact ih hb

def checkBoundedBlockWithPruning (oddSplit : OddSplitReplay) (fast : Bool) (B : ℕ)
    (prune : BoundedBranchPruning B) (fuel : ℕ) (b : Box) (cuts : List Box) (count value : ℕ) : Bool :=
  match expandPackedTokens count (bytesFromNat count value) 0 0 with
  | none => false
  | some data =>
    match replayWithSizeLimit true fast B boundedPoint boundedSweep prune oddSplit
        (λ q ↦ cuts.any (boxEqual q)) fuel b data with
    | some [] => true
    | _ => false

theorem checkBoundedBlockWithPruning_closes {oddSplit : OddSplitReplay} {fast : Bool} {B : ℕ}
    {prune : BoundedBranchPruning B} {b : Box} {cuts : List Box}
    (c5 : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (a2 : 1 < b.next) (a0 : Odd b.next)
    (h : checkBoundedBlockWithPruning oddSplit fast B prune fuel b cuts count value = true) :
    b.ClosedBelow B := by
  unfold checkBoundedBlockWithPruning at h
  split at h
  · contradiction
  · split at h
    · apply replayWithSizeLimit_closes _ a2 a0 ‹_›
      intro q hq
      obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
      exact (boxEqual_iff_eq q c).mp he ▸ c5.closedOfMem hc
    · contradiction

def checkBoundedBlockUsing (oddSplit : OddSplitReplay) (fast : Bool) (B : ℕ) :
    ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockWithPruning oddSplit fast B ((boundedPalettePruningWith fast).bounded B)

theorem checkBoundedBlockUsing_closes {oddSplit : OddSplitReplay} {fast : Bool} {B : ℕ} {b : Box} {cuts : List Box}
    (c5 : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (a2 : 1 < b.next) (a0 : Odd b.next)
    (h : checkBoundedBlockUsing oddSplit fast B fuel b cuts count value = true) :
    b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes c5 fuel count value a2 a0 h

def checkBoundedBlockWith : Bool → ℕ → ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockUsing .none

theorem checkBoundedBlockWith_closes {fast : Bool} {B : ℕ} {b : Box} {cuts : List Box}
    (c5 : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (a2 : 1 < b.next) (a0 : Odd b.next)
    (h : checkBoundedBlockWith fast B fuel b cuts count value = true) :
    b.ClosedBelow B :=
  checkBoundedBlockUsing_closes c5 fuel count value a2 a0 h

def checkBoundedBlock : ℕ → ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockWith false

theorem checkBoundedBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (c5 : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (a2 : 1 < b.next) (a0 : Odd b.next)
    (h : checkBoundedBlock B fuel b cuts count value = true) :
    b.ClosedBelow B :=
  checkBoundedBlockWith_closes c5 fuel count value a2 a0 h

end OddWeirdSubproblems

/-! A conditional modulus from an odd exponent at an open slot. -/

namespace OddWeirdSubproblems

theorem primeSucc_dvd_powerSum_of_odd (p : ℕ) {e : ℕ} (he : Odd e) :
    p + 1 ∣ powerSum p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => simp [powerSum, QA]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, powerSum, powerSum]
    rw [ZA]
    apply Nat.dvd_add ih
    have b3 : 2 * k + 2 + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [b3, pow_succ p (2 * k + 1 + 1)]
    have hs : p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1) * p =
        p ^ (2 * k + 1 + 1) * (p + 1) := by
      rw [Nat.mul_add, Nat.mul_one, QA]
    rw [hs]
    exact QV _ _

private def fixedSigma (ss : List Slot) : ℕ :=
  ((ss.filter Slot.fixed).map λ s ↦ powerSum s.prime s.exponent).prod

private theorem oddSlot_product_dvd {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (a8 : List.Forall₂ Slot.Fits ss xs)
    (hi : ss[i]? = some s) (hx : xs[i]? = some x) (j3 : s.fixed = false) (he : Odd x.2) :
    fixedSigma ss * (s.prime + 1) ∣ divisorSum xs := by
  induction a8 generalizing i with
  | nil => simp at hi
  | @cons t y ts ys ht _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hx
      subst t
      subst y
      have hd : s.prime + 1 ∣ powerSum x.1 x.2 := by
        rw [ht.2.1]
        exact primeSucc_dvd_powerSum_of_odd x.1 he
      have a3 : fixedSigma ts ∣ divisorSum ys := fixedPowerSum_prod_dvd ‹_›
      simpa only [fixedSigma, List.filter_cons, j3, Bool.false_eq_true, if_false, divisorSum,
        List.map_cons, List.prod_cons, Nat.mul_comm] using Q9 hd a3
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi hx
      have hd := ih hi hx
      cases htFixed : t.fixed
      · simpa only [fixedSigma, List.filter_cons, htFixed, Bool.false_eq_true, if_false, divisorSum,
          List.map_cons, List.prod_cons] using QJ hd (powerSum y.1 y.2)
      · have b3 : powerSum t.prime t.exponent = powerSum y.1 y.2 := by
          rw [ht.2.1, ht.2.2.2 htFixed]
        simpa only [fixedSigma, List.filter_cons, htFixed, if_true, divisorSum, List.map_cons,
          List.prod_cons, b3, Nat.mul_assoc] using
          QK (powerSum y.1 y.2) hd

/-- This stronger modulus persists through all completions of the old slots
in which the specified open slot has odd exponent. -/
def oddSlotModulus (b : Box) (s : Slot) : ℕ :=
  Nat.gcd (2 * number b.minimum) (fixedSigma b.slots * (s.prime + 1))

theorem oddSlotModulus_dvd_append {b : Box} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (a8 : List.Forall₂ Slot.Fits b.slots xs)
    (hi : b.slots[i]? = some s) (hx : xs[i]? = some x) (j3 : s.fixed = false) (he : Odd x.2)
    (tail : Coordinates) :
    oddSlotModulus b s ∣ 2 * number (xs ++ tail) ∧ oddSlotModulus b s ∣ divisorSum (xs ++ tail) := by
  constructor
  · rw [number_append]
    exact (QR _ _).trans
      (QK 2 (Qp (minimum_dvd a8) _))
  · rw [divisorSum_append]
    exact Qp
      ((Zd _ _).trans (oddSlot_product_dvd a8 hi hx j3 he)) _

end OddWeirdSubproblems

/-! Exclude the odd-exponent part of a box using its stronger divisor-sum modulus. -/

namespace OddWeirdSubproblems

def oddPrefixPaletteOk (b : Box) (s : Slot) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
    decide (2 * data.low ≤ divisorSum pre - number pre) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    paletteBudgetsOkAt true b (oddSlotModulus b s) G data

theorem oddPrefixPaletteOk_excludes {b : Box} {i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (j3 : s.fixed = false) (a6 : oddPrefixPaletteOk b s G k = true)
    {xs ys : Coordinates} {x : ℕ × ℕ}
    (a1 : b.Matches xs ys) (hx : xs[i]? = some x) (he : Odd x.2)
    (hv : PrimeCoordinates (xs ++ ys)) (hw : (number (xs ++ ys)).Weird)
    (b2 : ∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) : False := by
  simp only [oddPrefixPaletteOk, Bool.and_eq_true, decide_eq_true_eq] at a6
  obtain ⟨⟨⟨c6, f5⟩, a3⟩, d2⟩ := a6
  apply paletteBudgetsOkAt_excludes
    (Q := λ cs ↦ ∃ x, cs[i]? = some x ∧ Odd x.2) _ _ d2 xs ys a1 ⟨x, hx, he⟩
    hv hw b2
  · rintro cs a8 ⟨y, hy, hyodd⟩ ts
    exact oddSlotModulus_dvd_append a8 hi hy j3 hyodd ts
  · intro b8
    have j0 := d2
    simp only [paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at j0
    exact prefixCoverFromData b8 c6 f5 j0.1.1.2.1 j0.1.1.2.2.1
      j0.1.1.1.1 a3

private theorem forall₂_slot_at {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (a8 : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) :
    ∃ x, xs[i]? = some x ∧ s.Fits x ∧
      ∀ t : Slot, t.Fits x → List.Forall₂ Slot.Fits (ss.set i t) xs := by
  induction a8 generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hf rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      exact ⟨x, rfl, hf, λ v hv ↦ .cons hv rest⟩
    | succ i =>
      obtain ⟨y, hy, ns, k4⟩ := ih hi
      exact ⟨y, hy, ns, λ v hv ↦ .cons hf (k4 v hv)⟩

/-- An odd-exponent palette exclusion lets the next split skip odd
exponents immediately. Each child can be proved as an ordinary box. -/
theorem closeBelow_of_oddSlotSplit {b : Box} {B i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (j3 : s.fixed = false)
    (a6 : oddPrefixPaletteOk b s G k = true)
    (e7     : Even s.exponent →
      ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (q6     : let step := if Even s.exponent then 2 else 1
      ({b with slots := b.slots.set i {s with exponent := s.exponent + step}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys a1 hv a7 hw b2
  obtain ⟨x, hx, a8, k4⟩ := forall₂_slot_at a1.1 hi
  obtain t5 | a0 := Nat.even_or_odd x.2
  · have g0   := a8.2.2.1
    by_cases hs : Even s.exponent
    · by_cases b3 : s.exponent = x.2
      · exact e7 hs xs ys
          ⟨k4 _ ⟨a8.1, a8.2.1, g0, λ _ ↦ b3⟩, a1.2⟩ hv a7 hw b2
      · have g2 : s.exponent + 2 ≤ x.2 := by
          obtain ⟨a, ha⟩ := hs
          obtain ⟨c, hc⟩ := t5
          omega
        exact q6 xs ys
          ⟨k4       _ ⟨a8.1,   a8.2.1,   by simp [hs, g2],    by simp [j3]⟩,
            a1.2⟩ hv a7 hw b2
    · have g2 : s.exponent + 1 ≤ x.2 := by
        have t1 : s.exponent ≠ x.2 := λ b3 ↦ hs (b3.symm ▸ t5)
        omega
      exact q6 xs ys
        ⟨k4       _ ⟨a8.1,   a8.2.1,   by simp [hs, g2],    by simp [j3]⟩,
          a1.2⟩ hv a7 hw b2
  · exact oddPrefixPaletteOk_excludes hi j3 a6 a1 hx a0 hv hw b2

end OddWeirdSubproblems

/-! Decode optional checked odd-exponent exclusions in the bounded replay. -/

namespace OddWeirdSubproblems

private def readOddSplit (b : Box) (data : List ℕ) : Option (Option (ℕ × Slot) × List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  if tag = 0 then some (none, rest)
  else do
    let s ← b.slots[tag - 1]?
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if !s.fixed && oddPrefixPaletteOk b s G k then some (some (tag - 1, s), rest)
    else none

def fangOddSplit : OddSplitReplay where
  verify := readOddSplit
  sound := by
    intro b data i s rest B h
    unfold readOddSplit at h
    obtain ⟨⟨tag, input⟩, _, h⟩ := Qa.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨s', hs, h⟩ := Qa.mp h
      obtain ⟨⟨G, input⟩, _, h⟩ := Qa.mp h
      obtain ⟨⟨k, remaining⟩, _, h⟩ := Qa.mp h
      dsimp only at h
      split at h
      · have io : (!s'.fixed && oddPrefixPaletteOk b s' G k) = true := by assumption
        have ⟨he, a3⟩ := Prod.mk.inj (Option.some.inj h)
        have ⟨hi, p2⟩ := Prod.mk.inj (Option.some.inj he)
        subst i
        subst s
        obtain ⟨j3, c7⟩ := Zt.mp io
        exact closeBelow_of_oddSlotSplit hs (by simpa using j3) c7
      · contradiction

def checkParityBoundedBlock : ℕ → ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockUsing fangOddSplit true

theorem checkParityBoundedBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (c5 : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (a2 : 1 < b.next) (a0 : Odd b.next)
    (h : checkParityBoundedBlock B fuel b cuts count value = true) :
    b.ClosedBelow B :=
  checkBoundedBlockUsing_closes c5 fuel count value a2 a0 h

end OddWeirdSubproblems

/-!
For a primitive abundant number, write the excess as the sum of its proper divisors minus
the number itself. Representing the excess gives a pseudoperfect certificate by complementation.
For a coprime prime power extension of a deficient cofactor, translate a central interval of
cofactor sums using disjoint layers of divisors. For repeated primes, the deficiency of the
preceding level bounds the excess even when the exponent is large.
-/

-- This extends the divisor-sum criterion in PR 6970 and the primitive reduction in PR 2777.

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

open Finset ArithmeticFunction

namespace OddWeirdFinalPrime

/-- The three sufficient alternatives are the ordinary gap lift, four central intervals
translated by 0, q, u, u+q (where u=P+D), and direct base representation of E. -/
theorem final_prime_alternatives {P D q L g E : ℤ}
    (hg : 1 ≤ g) (hL : 1 ≤ L) (hD : 2 ≤ D) (hq : 3 ≤ q)
    (big : (2*g+1)*(2*L+8*g+8) ≤ P)
    (excess : E = 2*P-D*(q-1)) (low : L ≤ E) :
    (g*q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q*P) ∨
    (q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q ∧ E ≤ 2*P+D+q-L) ∨
    (L ≤ E ∧ E ≤ P-L) := by
  have gL : 0 ≤ g*L := Qy (by omega) (by omega)
  have gg : 0 ≤ g*g := Z4 g
  have g1L : 0 ≤ (g-1)*L := Qy (by omega) (by omega)
  have pbound : 5*L ≤ P := by nlinarith only [big,hg,hL,gg,g1L]
  have dpos : 0 ≤ D := by omega
  have dlt : D < P := by nlinarith only [excess,low,hL,Qy (show 0 ≤ q-3 by omega) dpos]
  by_cases small : g*q ≤ P-2*L+1
  · left
    refine ⟨small,?_⟩
    have t := Qz hq (show 0 ≤ P by omega)
    nlinarith only [t,dlt,pbound,hL]
  · have dcap : D < 8*g := by
      by_contra! h
      have k := Qi h (show 0 ≤ q-1 by omega)
      have w := Qy (show 0 ≤ g by omega) (show 0 ≤ q-2 by omega)
      nlinarith only [small,k,w,excess,low,pbound,hL]
    have bigq : 2*L+8*g+8 < q := by
      by_contra! h
      have k := Qi h (show 0 ≤ g by omega)
      nlinarith only [k,small,big,gg,gL,hg]
    by_cases overlap : q ≤ P-2*L+1
    · right; left
      have h := Qy dpos (show 0 ≤ q-1 by omega)
      exact ⟨overlap,by omega,by linarith only [excess,h,hD,bigq,hg,hL]⟩
    · right; right
      have k := Qi hD (show 0 ≤ q-1 by omega)
      exact ⟨low,by nlinarith only [k,excess,overlap,pbound]⟩

/-- Four translated intervals [L,P-L]+j have no internal gap for j=0,q,P+D,P+D+q. -/
theorem four_interval_join {P D q L A : ℤ} (w : q ≤ P-2*L+1) (v : D+2*L-1 ≤ q)
    (lo : L ≤ A) (hi : A ≤ 2*P+D+q-L) :
    (L ≤ A ∧ A ≤ P-L) ∨ (L ≤ A-q ∧ A-q ≤ P-L) ∨
    (L ≤ A-(P+D) ∧ A-(P+D) ≤ P-L) ∨
    (L ≤ A-(P+D+q) ∧ A-(P+D+q) ≤ P-L) := by omega

end OddWeirdFinalPrime


namespace OddWeirdRepeatedFinal

/-- For deficient b with positive proper-divisor sum P and deficiency D,
a primitive abundant extension by q^a with a≥2 needs D(q−2)<2P<D(q−1).
In particular q fits below the central interval width and the deficiency is at least three. -/
theorem repeated_bounds {P D q L : ℤ} (hD : 0<D) (hq : 3≤q)
    (large : 6*L≤P) (low : D*(q-2)<2*P) (high : 2*P<D*(q-1))
    (divone : ¬ D ∣ 2*P) :
    3≤D ∧ q≤P-2*L+1 := by
  have three : 3≤D := by
    by_contra! bad
    interval_cases D <;> simp at divone
  refine ⟨three,?_⟩
  have a := Qz three (show 0≤q-2 by omega)
  omega

/-- No multiple of D lies strictly between two consecutive multiples of positive D. -/
theorem nondivisor {P D q : ℤ} (hD : 0<D)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) : ¬D ∣ 2*P := by
  rintro ⟨x,h⟩
  rw [h] at low high
  have a := (mul_lt_mul_iff_right₀ hD).mp low
  have b := (mul_lt_mul_iff_right₀ hD).mp high
  omega

/-- Both alternatives give a divisor-sum cover from just the first two q layers. -/
theorem repeated_alternatives {P D q L g E : ℤ} (hg : 1≤g) (hL : 1≤L)
    (hD : 0<D) (hq : 3≤q) (big : (2*g+1)*(2*L+8*g+8)≤P)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) (excess : E≤2*P+D-q) :
    (g*q≤P-2*L+1 ∧ D+2*L-1≤q*P ∧ E≤2*P+D+q*P-L) ∨
    (q≤P-2*L+1 ∧ D+2*L-1≤q ∧ E≤2*P+D+q-L) := by
  have gL := Qy (show 0≤g-1 by omega) (show 0≤L by omega)
  have gg := Z4 g
  have pl : 6*L≤P := by nlinarith only [big,hg,gL,gg]
  have pd : D<2*P := by nlinarith only [low,Qy (show 0≤D by omega) (show 0≤q-3 by omega)]
  obtain ⟨_,qw⟩ := repeated_bounds hD hq pl low high (nondivisor hD low high)
  by_cases small : g*q≤P-2*L+1
  · left
    have covers := Qz hq (show 0≤P by omega)
    exact ⟨small, by omega, by omega⟩
  · right
    have largeQ : 2*L+8*g+8<q := by
      by_contra! h
      have k := Qi h (show 0≤g by omega)
      nlinarith only [k,small,big,gg,gL,hg,hL]
    have dcap : D<8*g := by
      by_contra! h
      have k := Qz h (show 0≤q-2 by omega)
      have w := Qy (show 0≤g by omega) (show 0≤q-4 by omega)
      nlinarith only [k,low,small,pl,hL,w]
    exact ⟨qw,by omega,by omega⟩


/-- For b coprime to q put P=σ(b)−b, D=b−P, and E(j)=σ(b*q^j)−2*b*q^j.
Multiplicativity gives the displayed recurrence. Its closed form supplies both
strict bounds and the upper bound used in the interval certificate. -/
theorem repeat_from_excess {P D q : ℤ} (hq : 0 < q-1) (hs : 0 < 2*P+D)
    (E : ℕ → ℤ) (base : E 0 = -D)
    (next : ∀ j, E (j+1) = q*E j+(2*P+D))
    (j : ℕ) (firstDef : E 1 < 0) (previousDef : E j < 0) (abundant : 0 < E (j+1)) :
    D*(q-2)<2*P ∧ 2*P<D*(q-1) ∧ E (j+1)≤2*P+D-q := by
  have closed (t : ℕ) : (q-1)*E t = q^t*(2*P-D*(q-2))-(2*P+D) := by
    induction t with
    | zero => rw [base,pow_zero]; ring
    | succ t ih =>
      rw [next,pow_succ]
      calc
        _ = q*((q-1)*E t)+(q-1)*(2*P+D) := by ring
        _ = _ := by rw [ih]; ring
  have c := closed (j+1)
  have prodPos := mul_pos hq abundant
  have pos : 0 < 2*P-D*(q-2) := by
    by_contra! h
    have x := mul_nonpos_of_nonneg_of_nonpos (Z7 (show 0 ≤ q by omega) (j+1)) h
    omega
  have one := next 0
  rw [base] at one
  have qNonneg : 0≤q := by omega
  have neg := Qi (show E j ≤ -1 by omega) qNonneg
  refine ⟨by omega,?_,?_⟩
  · nlinarith only [firstDef,one]
  · rw [next]; linarith only [neg]

end OddWeirdRepeatedFinal


namespace OddWeirdPowerLayers

/-- The directed gap bound on A means each integer k before the largest index
is within g-1 above an index in A. Each index translates an interval by r*i. -/
theorem index_for_translate {A : Set ℤ} {T L H g r x : ℤ}
    (hr : 0<r) (wide : r*g≤H-L+1) (last : T∈A)
    (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (lo : L≤x) (hi : x≤H+r*T) :
    ∃ i ∈ A,  L≤x-r*i ∧ x-r*i≤H := by
  by_cases finished : L+r*T≤x
  · exact ⟨T,last,by omega,by omega⟩
  let k := (x-L)/r
  have kp : k<T := Int.ediv_lt_of_lt_mul hr (by rw [Q8 T r]; omega)
  obtain ⟨i,mem,lower,upper⟩ := gap k (Int.ediv_nonneg (by omega) (by omega)) kp
  have decomp := Int.emod_add_mul_ediv (x-L) r
  change (x-L)%r + r*k = x-L at decomp
  have remLo := Int.emod_nonneg (x-L) (by omega : r≠0)
  have remHi := Int.emod_lt_of_pos (x-L) hr
  have left := Qi upper (le_of_lt hr)
  have right := Qi (show k-g+1 ≤ i by omega) (le_of_lt hr)
  rw [mul_add,mul_sub,mul_one] at right
  exact ⟨i,mem,by omega,by omega⟩

/-- Suppose A is the proper-divisor sums of b*r^j, B those of b, and C those of
b*r^(j+1). The two layer hypotheses follow by disjointness when r is prime and
coprime to b. All divisors of b occur unscaled, and r multiplies the proper
divisors of the previous level. -/
theorem middle_next {A B C : Set ℤ} {T P b L g r : ℤ}
    (hr : 0<r) (wide : r*g≤P-2*L+1) (overlap : b+2*L≤P+r*T+1)
    (endA : T∈A) (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (central : ∀ y : ℤ,L≤y → y≤P-L → y∈B)
    (layers : ∀ i ∈ A, ∀ y∈B,y+r*i∈C ∧ b+y+r*i∈C) :
    ∀ x : ℤ,L≤x → x≤b+P+r*T-L → x∈C := by
  intro x low high
  by_cases first : x≤P-L+r*T
  · obtain ⟨i,hi,h,k⟩ := index_for_translate hr (show r*g≤(P-L)-L+1 by omega) endA gap low first
    have represented := (layers i hi _ (central _ h k)).1
    convert represented using 1
    ring
  · obtain ⟨i,hi,h,k⟩ := index_for_translate (x:=x-b) hr (show r*g≤(P-L)-L+1 by omega) endA gap
      (show L≤x-b by omega) (show x-b≤(P-L)+r*T by omega)
    have represented := (layers i hi _ (central _ h k)).2
    convert represented using 1
    ring

end OddWeirdPowerLayers

/-- A subset of proper divisors representing the excess leaves a subset summing to m. -/
theorem pseudoperfect_of_excess {m : ℕ} (pos : 0 < m) {s : Finset ℕ}
    (subset : s ⊆ m.properDivisors)
    (sum : (∑ d ∈ s, (d : ℤ)) = (sigma 1 m : ℤ) - 2 * (m : ℤ)) : m.Pseudoperfect := by
  classical
  have total : (sigma 1 m : ℤ) = (∑ d ∈ m.properDivisors, (d : ℤ)) + m := by
    rw [Qt, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  have rest := QM subset (f := λ x : ℕ ↦ (x : ℤ))
  refine ⟨pos, m.properDivisors \ s, sdiff_subset, Int.ofNat_inj.mp ?_⟩
  push_cast
  linarith only [sum,total,rest]

set_option maxHeartbeats 2400000 in
/-- A dense middle interval and a directed gap bound for the proper-divisor sums of b
certify every indicated prime-power extension, with no bound on its size or prime count. -/
theorem certified_prime_power {b q j : ℕ} (bpos : 1 < b) (hq : q.Prime)
    (coprime : b.Coprime q) (q3 : 3 ≤ q)
    (primitive : ∀ d ∈ (b*q^(j+1)).properDivisors, d.Deficient)
    (L g : ℤ) (lpos : 1 ≤ L) (gpos : 1 ≤ g)
    (high : L ≤ (sigma 1 (b*q^(j+1)) : ℤ) - 2 * (b*q^(j+1) : ℕ)) :
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := λ x : ℤ ↦ ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    (2*g+1)*(2*L+8*g+8) ≤ P → (j = 0 → 2 ≤ (b : ℤ) - P) →
    (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
    (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
    ¬(b*q^(j+1)).Weird := by
  classical
  let represented (n : ℕ) (x : ℤ) : Prop :=
    ∃ s : Finset ℕ, s ⊆ n.properDivisors ∧ (∑ d ∈ s, (d : ℤ)) = x
  let properTotal (n : ℕ) : ℤ := ∑ d ∈ n.properDivisors, (d : ℤ)
  let excess (n : ℕ) : ℤ := (sigma 1 n : ℕ) - 2*(n : ℤ)

  -- Unscaled divisors of b and q-scaled proper divisors of a preceding level are disjoint.
  have combine {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1 < q) {s t : Finset ℕ} (hs : s ⊆ b.divisors) (ht : t ⊆ m.properDivisors) :
      represented (q*m) ((∑ d ∈ s, (d : ℤ)) + q * ∑ d ∈ t, (d : ℤ)) := by
    let f (x : ℕ) := q*x
    have positive : 0 < q := by omega
    have inj : Function.Injective f := λ x y eq ↦ Nat.eq_of_mul_eq_mul_left positive eq
    have subset : s ⊆ (q*m).properDivisors := by
      intro x hx
      have d := QL (hs hx)
      have dm := d.trans bm
      refine Nat.mem_properDivisors.mpr ⟨dm.trans (QV _ _),?_⟩
      exact lt_of_le_of_lt (Qk hm dm) (by simpa using Qx hq hm)
    have scaled : t.image f ⊆ (q*m).properDivisors := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Z1.mp hx
      obtain ⟨div,lt⟩ := Nat.mem_properDivisors.mp (ht hz)
      exact Nat.mem_properDivisors.mpr ⟨QK q div,Qf lt positive⟩
    have separate : Disjoint s (t.image f) := by
      apply Q3.mpr
      intro x hx n4
      obtain ⟨z,hz,rfl⟩ := Z1.mp n4
      exact hn ((Qh q z).trans (QL (hs hx)))
    refine ⟨s ∪ t.image f,Z3 subset scaled,?_⟩
    rw [Zh separate,sum_image (λ x _ y _ eq ↦ inj eq),Finset.mul_sum]
    simp [f]

  -- At each level the unscaled set can also include b itself.
  have layers {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1<q) {i y : ℤ} (hi : represented m i) (hy : represented b y) :
      represented (q*m) (y+q*i) ∧ represented (q*m) (b+y+q*i) := by
    obtain ⟨s,hs,rfl⟩ := hy
    obtain ⟨t,ht,rfl⟩ := hi
    have hb : b≠0 := by
      intro z
      subst b
      exact hm.ne' (by simpa using bm)
    have full : insert b s ⊆ b.divisors := by
      rw [←Nat.insert_self_properDivisors hb]
      exact QX _ hs
    constructor
    · exact combine hm bm hn hq (hs.trans Nat.properDivisors_subset_divisors) ht
    · have nb : b ∉ s := λ h ↦ Nat.self_notMem_properDivisors (hs h)
      simpa [QF nb] using combine hm bm hn hq full ht
  have complement {n : ℕ} (hn : 0<n) {e : ℤ} (rep : represented n e)
      (total : (∑ x ∈ n.properDivisors, (x : ℤ)) = n+e) : ¬n.Weird := by
    obtain ⟨s,hs,h⟩ := rep
    rintro ⟨_,no⟩
    apply no (pseudoperfect_of_excess hn hs ?_)
    rw [Qt, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    push_cast
    linarith only [h,total]
  have sigma_split (n : ℕ) : (sigma 1 n : ℤ) = properTotal n + n := by
    rw [Qt,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp [properTotal]

  -- Multiplicativity gives a recurrence for the excess along a prime power.
  have excess_step {b q : ℕ} (prime : q.Prime) (cop : b.Coprime q) (j : ℕ) :
      excess (b*q^(j+1)) = q*excess (b*q^j)+(sigma 1 b : ℕ) := by
    have recurEq : sigma 1 (b*q^(j+1)) = q*sigma 1 (b*q^j)+sigma 1 b := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right (j+1)),
          isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right j),
          Zb prime,Zb prime,geom_sum_succ]
      ring
    dsimp [excess]
    rw [recurEq]
    push_cast
    ring

  -- The deficient preceding level bounds the excess of a repeated-prime extension.
  have not_weird_repeated_final {b q j : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : properTotal b < b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (firstDef : excess (b*q)<0) (prevDef : excess (b*q^j)<0)
      (high : L≤excess (b*q^(j+1))) : ¬(b*q^(j+1)).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E (t : ℕ) := excess (b*q^t)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have sig : (sigma 1 b : ℤ)=2*P+D := by rw [sigma_split]; dsimp [P,D]; ring
    have sPos : 0<2*P+D := by rw [←sig]; exact_mod_cast (sigma_pos_iff.mpr bpos : 0<sigma 1 b)
    have dPos : 0<D := by dsimp [D,P]; omega
    have recurEq (t : ℕ) : E (t+1)=(q : ℤ)*E t+(2*P+D) := by rw [←sig]; exact excess_step prime cop t
    have e0 : E 0 = -D := by simp only [E,pow_zero,mul_one,excess,sig]; dsimp [D]; ring
    have one : E 1<0 := by simpa [E] using firstDef
    obtain ⟨l,h,e⟩ := OddWeirdRepeatedFinal.repeat_from_excess (q:=(q:ℤ)) (by omega) sPos
      E e0 recurEq j one prevDef (Z8 (by omega : 0<L) high)
    have alt := OddWeirdRepeatedFinal.repeated_alternatives (P:=P) (D:=D) (E:=E (j+1)) gpos lpos dPos hq large l h e
    have total : represented b P := ⟨_,λ _ h ↦ h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q^(j+1)) (y+q*i) ∧ represented (b*q^(j+1)) (b+y+q*i) := by
      have divis : b ∣ b*q^j := Qh _ _
      have pos : 0<b*q^j := by positivity
      obtain ⟨t,sub,ht⟩ := hi
      have inclusion : represented (b*q^j) i := by
        refine ⟨t,λ d hd ↦ ?_,ht⟩
        obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (sub hd)
        exact Nat.mem_properDivisors.mpr ⟨dvd.trans divis,Z8 lt (Qk pos divis)⟩
      have gw := layers pos divis (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt inclusion hy
      convert gw using 2 <;> ring
    have can : represented (b*q^(j+1)) (E (j+1)) := by
      rcases alt with ⟨wide,join,cap⟩|⟨wide,join,cap⟩
      · exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q^(j+1)) z) (P:=P) (T:=P) (b:=(b:ℤ))
          (by omega : (0:ℤ)<q) (by simpa only [Q8 (q:ℤ) g] using wide) (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (λ i hi y hy ↦ translate i y hi hy)
          _ high (by change E (j+1) ≤ 2*P+((b:ℤ)-P)+q*P-L at cap; omega)
      · have bEq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [bEq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [bEq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
    apply complement (by positivity) can
    change properTotal (b*q^(j+1)) = _ + excess (b*q^(j+1))
    dsimp only [excess]
    rw [sigma_split]
    ring

  -- For a simple final prime the excess is affine in q.
  have not_weird_simple_final {b q : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : 2 ≤ (b:ℤ) - properTotal b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (high : L≤excess (b*q)) : ¬(b*q).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E := excess (b*q)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have formula : E=2*P-D*(q-1) := by
      have first := excess_step prime cop 0
      simp only [pow_zero,pow_one,mul_one,zero_add] at first
      dsimp only [E,P,D]
      rw [first]
      unfold excess
      rw [sigma_split b]
      ring
    have cases' := OddWeirdFinalPrime.final_prime_alternatives gpos lpos deficient hq large formula high
    have total : represented b P := ⟨_,λ _ h ↦ h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q) (y+q*i) ∧ represented (b*q) (b+y+q*i) := by
      simpa only [Q8 q b] using layers bpos (dvd_refl _) (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt hi hy
    have can : represented (b*q) E := by
      rcases cases' with ⟨wide,join⟩|⟨wide,join,cap⟩|basic
      · have gb := Qy (show 0≤g-1 by omega) (show 0≤L by omega)
        have gg := Z4 g
        have pL : L≤P := by change _≤P at large; nlinarith only [large,gpos,lpos,gb,gg]
        have qP := Qz hq (show 0≤P by omega)
        have prod := Qy (show 0≤D by exact ZK (by decide : (0:ℤ)≤2) deficient) (show 0≤(q:ℤ)-1 by omega)
        exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q) z) (P:=P) (T:=P) (b:=(b:ℤ)) (by omega : (0:ℤ)<q)
          (by simpa only [Q8 (q:ℤ) g] using wide)
          (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (λ i hi y hy ↦ translate i y hi hy)
          _ high (by dsimp only [D] at formula prod; omega)
      · have eq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [eq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [eq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
      · simpa using (translate 0 _ zero (middle _ basic.1 basic.2)).1
    apply complement (by positivity) can
    change properTotal (b*q) = _ + excess (b*q)
    dsimp only [excess]
    rw [sigma_split]
    ring

  intro P R large simple middle gap weird
  change (2*g+1)*(2*L+8*g+8) ≤ properTotal b at large
  change L ≤ excess (b*q^(j+1)) at high
  by_cases zero : j = 0
  · subst j
    simp only [zero_add, pow_one] at weird high
    exact not_weird_simple_final bpos hq coprime q3 L g gpos lpos
      (simple rfl) large middle gap high weird
  · have earlier (k : ℕ) (hk : k < j+1) : properTotal (b*q^k) < (b*q^k : ℕ) := by
      have mem : b*q^k ∈ (b*q^(j+1)).properDivisors := Nat.mem_properDivisors.mpr
        ⟨QK b (Zq q hk.le),
         Qf (Nat.pow_lt_pow_right hq.one_lt hk) (by omega)⟩
      have defic := primitive _ mem
      change ∑ d ∈ (b*q^k).properDivisors, d < b*q^k at defic
      dsimp only [properTotal]
      rw [← Nat.cast_sum]
      exact_mod_cast defic
    have earlierEx (k : ℕ) (hk : k < j+1) : excess (b*q^k) < 0 := by
      dsimp only [excess]
      rw [sigma_split]
      linarith only [earlier k hk]
    have defBase : properTotal b < b := by simpa using earlier 0 (by omega)
    have defFirst : excess (b*q) < 0 := by simpa using earlierEx 1 (by omega)
    exact not_weird_repeated_final bpos hq coprime q3 L g gpos lpos defBase
      large middle gap defFirst (earlierEx j (by omega)) high weird

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

namespace OddWeird

/-- The excess of a coprime prime-power completion gives a linear equation
in the full prime power. Integer subtraction retains the sign of the
coefficient even before the deficiency of the base has been determined. -/
theorem primePowerCompletionIdentity {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (2 * (m : ℤ) - (2 * m - s) * q) * (q : ℤ) ^ a = s + e * (q - 1 : ℤ) := by
  rw [(hc.pow_right a).sum_divisors_mul, hs, Qv hq] at he
  have h := congrArg (λ v : ℕ ↦ (v : ℤ)) he
  push_cast at h
  have hg := geom_sum_mul (q : ℤ) (a + 1)
  rw [pow_succ] at hg
  linear_combination (q - 1 : ℤ) * h - (s : ℤ) * hg

/-- Above the first exponent and below the base divisor sum in excess,
the completing prime lies in a strict interval of length one. -/
theorem primePowerCompletionWindow {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s) (ha : 2 ≤ a) (ki : e < s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (s : ℤ) < (2 * m - s : ℤ) * q ∧ (2 * m - s : ℤ) * q < 2 * m := by
  have hi := primePowerCompletionIdentity hq hc hs he
  let Q : ℤ := q
  let S : ℤ := s
  let D : ℤ := 2 * m - S
  let H : ℤ := 2 * m - D * Q
  change H * Q ^ a = S + e * (Q - 1) at hi
  have hQ : 1 < Q := by dsimp [Q]; exact_mod_cast hq.one_lt
  have hE : (e : ℤ) < S := by dsimp [S]; exact_mod_cast ki
  have hS : 0 < S := by have := Int.natCast_nonneg e; omega
  have hH : 0 < H := by
    by_contra! h
    have ht := mul_nonpos_of_nonpos_of_nonneg h (Z7 (by omega : 0 ≤ Q) a)
    have hh := Qy (Int.natCast_nonneg e) (by omega : 0 ≤ Q-1)
    omega
  have f1 : Q ^ 2 ≤ Q ^ a := pow_le_pow_right₀ (by omega) ha
  have m6 := Qi f1 hH.le
  have b3 := ZB hE (by omega : 0 < Q-1)
  have hl : H * Q * Q < S * Q := by nlinarith [hi, m6, b3]
  have jp : H * Q < S := lt_of_mul_lt_mul_right hl (by omega : 0 ≤ Q)
  change S < D * Q ∧ D * Q < 2 * m
  refine ⟨?_, by dsimp [H] at hH; omega⟩
  by_contra! h
  have e6 := Qy (ZO.mpr h) (by omega : 0 ≤ Q-1)
  dsimp [H, D] at jp e6
  nlinarith

/-- A deficiency smaller than the fresh odd prime gives the same strict
window, including the lower bound on the completing prime. -/
theorem primePowerDeficiencyWindow {m q a j s : ℕ} (hq : q.Prime) (ho : Odd q)
    (hc : m.Coprime q) (hs : (∑ d ∈ m.divisors, d) = s) (ha : 2 ≤ a)
    (hj : j < q)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) + j = 2 * (m * q ^ a)) :
    (s : ℤ) < (2 * m - s : ℤ) * q ∧ (2 * m - s : ℤ) * q < 2 * m := by
  rw [(hc.pow_right a).sum_divisors_mul, hs, Qv hq] at he
  have h := congrArg (λ v : ℕ ↦ (v : ℤ)) he
  push_cast at h
  have hg := geom_sum_mul (q : ℤ) (a + 1)
  rw [pow_succ] at hg
  let H : ℤ := 2 * m - (2 * m - s) * q
  have hi : H * (q : ℤ) ^ a = s - j * (q - 1 : ℤ) := by
    dsimp [H]
    linear_combination (q - 1 : ℤ) * h - (s : ℤ) * hg
  have bo : 1 < (q : ℤ) := by exact_mod_cast hq.one_lt
  have np : (j : ℤ) < q := by exact_mod_cast hj
  have f1 : (q : ℤ) ^ 2 ≤ (q : ℤ) ^ a := pow_le_pow_right₀ (by omega) ha
  have hH : 0 < H := by
    have hn : H ≠ 0 := by
      intro b3
      have hd : (q : ℤ) ∣ 2 * m := ⟨2*m-s, by dsimp [H] at b3; linarith⟩
      have n6 : q ∣ 2 * m := by exact_mod_cast hd
      rcases hq.dvd_mul.mp n6 with oc | oa
      · have := Qk (by decide : 0 < 2) oc
        obtain ⟨k,hk⟩ := ho
        omega
      · exact (Nat.Prime.not_dvd_one hq) (hc ▸ Nat.dvd_gcd oa (dvd_refl q))
    by_contra! hh
    have fb : H ≤ -1 := by omega
    have c2 := Qz fb (Z7 (by omega : 0 ≤ (q : ℤ)) a)
    have kx := Qz np.le (by omega : 0 ≤ (q : ℤ)-1)
    nlinarith
  have m6 := Qi f1 hH.le
  have pf := Qy (Int.natCast_nonneg j) (by omega : 0 ≤ (q : ℤ)-1)
  have c9 : H * (q : ℤ) < s := by
    have kw := mul_pos hH (mul_pos (by omega : 0 < (q : ℤ)) (by omega : 0 < (q : ℤ)-1))
    nlinarith
  constructor
  · by_contra! hh
    have e6 := Qy (ZO.mpr hh) (by omega : 0 ≤ (q : ℤ)-1)
    dsimp [H] at c9
    nlinarith
  · dsimp [H] at hH
    omega

end OddWeird

namespace OddWeirdSubproblems

open Finset

private theorem attained_below_of_prefixGap {ds : List ℕ} {G : ℕ}
    (d8 : PrefixGapBound G ds) (hG : 0 < G) (b6 : ds.Nodup) :
    ∀ k ≤ ds.sum, ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i := by
  induction ds using List.reverseRecOn with
  | nil =>
    intro k hk
    have pu : k = 0 := by simpa using hk
    subst k
    exact ⟨0, by omega, le_rfl, ∅, by simp, by simp⟩
  | append_singleton ds d ih =>
    rw [QB] at b6
    have split {ws : List ℕ} {R : ℕ} (h : PrefixGapBound R (ws ++ [d])) :
        PrefixGapBound R ws ∧ d ≤ R + ws.sum := by
      induction ws generalizing R with
      | nil => exact ⟨trivial, by simpa [PrefixGapBound] using h.1⟩
      | cons a as ih =>
        obtain ⟨ha, hh⟩ := h
        obtain ⟨hg, hd⟩ := ih hh
        exact ⟨⟨ha, hg⟩, by simp only [List.sum_cons]; omega⟩
    obtain ⟨hp, hd⟩ := split d8
    have old_subset : ds.toFinset ⊆ (ds ++ [d]).toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (QC _ (List.mem_toFinset.mp hx))
    intro k hk
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at hk
    by_cases c9 : k ≤ ds.sum
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp b6.1 k c9
      exact ⟨i, hg, hi, t, ht.trans old_subset, hs⟩
    by_cases kz : k < d
    · exact ⟨ds.sum, by omega, by omega, ds.toFinset, old_subset,
        sum_toFinset_of_nodup b6.1⟩
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp b6.1 (k - d) (by omega)
      have e5 : d ∉ t := by
        intro h
        exact b6.2.2 d (List.mem_toFinset.mp (ht h)) d (by simp) rfl
      refine ⟨d + i, by omega, by omega, insert d t, ?_, ?_⟩
      · exact Zm (by simp) (ht.trans old_subset)
      · rw [QF e5, hs]

/-- The sort-based gap certificate supplies a subset sum at most (G-1)
below each target. This is the directed bound used by Fang's last-prime reduction. -/
theorem attained_below_of_gapUpTo {n G k : ℕ}
    (d8 : GapUpTo n G) (hG : 0 < G) (hk : k ≤ ∑ d ∈ n.properDivisors, d) :
    ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum n.properDivisors i := by
  let ds := n.properDivisors.sort
  have b6 : ds.Nodup := QD _ _
  have ea : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  have a5 := sum_toFinset_of_nodup b6
  rw [ea] at a5
  have h : ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i :=
    attained_below_of_prefixGap d8.prefixGapBound_sort hG b6 k (a5 ▸ hk)
  rwa [ea] at h


end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

/-- The last prime occurs to exponent one only if the deficiency of the
cofactor divides its divisor sum minus the prescribed excess. -/
theorem lastPrime_dvd_of_excess {u p E : ℕ} (hp : p.Prime) (hc : u.Coprime p)
    (he : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    D * p = s - E := by
  dsimp only
  have primeSum : (∑ d ∈ p.divisors, d) = p + 1 := by
    simpa [QP, QA] using
      (Qv (k := 1) (f := id) hp)
  rw [hc.sum_divisors_mul, primeSum, Nat.mul_add, Nat.mul_one] at he
  have e6 := Nat.sub_mul (2 * u) (∑ d ∈ u.divisors, d) p
  rw [Nat.mul_assoc] at e6
  omega

/-- The unique possible last prime at an exponent at least two when the
prescribed excess is small, together with the exact size of its power. -/
theorem lastPrime_forced_of_small_excess {u p a E : ℕ} (hp : p.Prime)
    (hc : u.Coprime p) (ha : 2 ≤ a) (c0 : u.Deficient)
    (hE : E < ∑ d ∈ u.divisors, d)
    (he : (∑ d ∈ (u * p ^ a).divisors, d) = 2 * (u * p ^ a) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    p = (2 * u - 1) / D ∧
      (2 * u - D * p) * p ^ a = s + E * (p - 1) := by
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change p = (2 * u - 1) / D ∧ (2 * u - D * p) * p ^ a = s + E * (p - 1)
  have bl : s < 2 * u := by
    change (∑ d ∈ u.divisors, d) < 2 * u
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at c0
    omega
  have hd : (D : ℤ) = 2 * (u : ℤ) - s := by
    dsimp [D]
    push_cast [QW bl.le]
    rfl
  obtain ⟨hl, hh⟩ := OddWeird.primePowerCompletionWindow hp hc (s := s) rfl ha hE he
  rw [← hd] at hl hh
  have jp : s < D * p := by exact_mod_cast hl
  have fb : D * p < 2 * u := by exact_mod_cast hh
  have n6 : D + s = 2 * u := Qd bl.le
  constructor
  · symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p D]
      omega
  have iden := OddWeird.primePowerCompletionIdentity hp hc (s := s) rfl he
  rw [← hd] at iden
  have e6 : D * p ≤ 2 * u := fb.le
  have k6 : 1 ≤ p := hp.one_lt.le
  exact_mod_cast (show ((2 * u - D * p : ℕ) : ℤ) * (p : ℤ)^a =
      (s : ℤ) + (E : ℤ) * ((p - 1 : ℕ) : ℤ) by
    push_cast [QW e6, QW k6]
    exact iden)


end OddWeirdSubproblems

/-! Use the merged final-prime gap theorem with a finite low-excess check. -/

namespace OddWeirdSubproblems

open Finset
open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

/-- A fixed cofactor with a central interval reduces the last prime to a
finite list of low excesses. The cutoff is a hypothesis on the completion. -/
theorem lastPrime_not_weird_of_small_excess_check {B u p a C G : ℕ}
    (hu : 1 < u) (hp : p.Prime) (s9 : 3 ≤ p) (hc : u.Coprime p) (ha : 0 < a)
    (c2 : u * p ^ a < B)
    (b1 : ∀ d ∈ (u * p ^ a).properDivisors, d.Deficient)
    (hC : 0 < C) (hG : 0 < G)
    (g9 : (2 * G + 1) * (2 * C + 8 * G + 8) ≤ ∑ d ∈ u.properDivisors, d)
    (c0 : 2 ≤ u - ∑ d ∈ u.properDivisors, d)
    (a4 : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (g5 : DenseLowSums u.properDivisors C G)
    (c9     : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let q := (2 * u - 1) / D
      ∀ E, 0 < E → E < C →
        HasSubsetSum u.properDivisors E ∨
          ((s - E) % D ≠ 0 ∧ (p ≠ q ∨ B ≤ u * q ^ 2 ∨
            s + E * (q - 1) < (2 * u - D * q) * q ^ 2))) :
    ¬ (u * p ^ a).Weird := by
  intro hw
  let n := u * p ^ a
  let T := ∑ d ∈ u.properDivisors, d
  let E := (∑ d ∈ n.properDivisors, d) - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  have hs : s = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hT : 2 * C ≤ T := by
    have h := (Qs (2 * C + 8 * G + 8) (by omega : 0 < 2 * G + 1)).trans g9
    omega
  have ph : 2 ≤ u - T := c0
  have mq : C ≤ s := by omega
  have nu : 0 < E := Q5 hw.1
  have he : (∑ d ∈ n.divisors, d) = 2 * n + E := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have o1 : n < ∑ d ∈ n.properDivisors, d := hw.1
    dsimp [E]
    omega
  have al : ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) - 2 * (n : ℤ) = E := by
    rw [Qt, he]
    push_cast
    ring
  by_cases d5 : E < C
  · rcases c9 E nu d5 with ⟨t, ht, a5⟩ | ⟨n1, k7⟩
    · have b4 := properDivisors_subset_of_dvd hw.1.pos (Qh u (p ^ a))
      have iy : (∑ d ∈ t, (d : ℤ)) = (E : ℤ) := by rw [← Nat.cast_sum, a5]
      exact hw.2 (pseudoperfect_of_excess hw.1.pos (ht.trans b4) (iy.trans al.symm))
    by_cases i6 : a = 1
    · have db : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E := by
        simpa [n, i6] using he
      have e6 : D * p = s - E := lastPrime_dvd_of_excess hp hc db
      exact n1 (Zk ⟨p, e6.symm⟩)
    · have ju : 2 ≤ a := by omega
      have iv : u.Deficient := by change T < u; omega
      obtain ⟨s1, nr⟩ :=
        lastPrime_forced_of_small_excess hp hc ju iv (d5.trans_le mq) he
      have f1 : p ^ 2 ≤ p ^ a := Ql hp.pos ju
      rcases k7 with h | h | h
      · exact h s1
      · rw [← s1] at h
        exact c2.not_ge (h.trans (Qb u f1))
      · rw [← s1] at h
        exact (h.not_ge ((Qb (2 * u - D * p) f1).trans_eq nr))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have high : (C : ℤ) ≤ (ArithmeticFunction.sigma 1 (u * p ^ (j + 1)) : ℤ) -
        2 * ((u * p ^ (j + 1) : ℕ) : ℤ) := by
      change (C : ℤ) ≤ _ - 2 * (n : ℤ)
      rw [al]
      exact_mod_cast Nat.le_of_not_lt d5
    have ch : (∑ d ∈ u.properDivisors, (d : ℤ)) = (T : ℤ) := by simp [T]
    have kl : (2 * (G : ℤ) + 1) * (2 * (C : ℤ) + 8 * (G : ℤ) + 8) ≤
        ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [ch]
      exact_mod_cast g9
    have iw : (2 : ℤ) ≤ (u : ℤ) - ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [ch]
      omega
    refine certified_prime_power hu hp hc s9 b1 (C : ℤ) (G : ℤ)
      (by omega) (by omega) high kl (λ _ ↦ iw) ?_ ?_ hw
    · intro y hy s5
      rw [ch] at s5
      have dk : y = (y.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      obtain ⟨t, ht, s8⟩ := a4 y.toNat (by omega) (by omega)
      refine ⟨t, ht, ?_⟩
      rw [dk, ← Nat.cast_sum, s8]
    · intro k hk nn
      rw [ch] at nn
      have pt : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      obtain ⟨i, hi, pw, t, ht, s8⟩ := attained_below_of_gapUpTo
        (gapUpTo_of_central_and_low hG hT a4 g5) hG (k := k.toNat) (by omega)
      refine ⟨(i : ℤ), ⟨t, ht, ?_⟩, by omega, by omega⟩
      rw [← Nat.cast_sum, s8]


end OddWeirdSubproblems

/-! Verify the last-prime rule against an exact factorization prefix. -/

namespace OddWeirdSubproblems

open Finset

/-- Check a terminal box with all core exponents fixed by reducing low
excesses to at most one possible final prime above exponent one. -/
def lastPrimeBoxOk (B : ℕ) (b : Box) (G k : ℕ) : Bool :=
  let fs := b.minimum
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  let D := 2 * u - s
  let q := (2 * u - 1) / D
  let pre := fs.take k
  let data := buildCentralCover pre
  let C := data.low
  let bits := subsetBits data.seed
  decide (1 < u ∧ 0 < G ∧ 0 < C ∧ 2 ≤ D ∧ b.remaining = 1 ∧
    (2 * G + 1) * (2 * C + 8 * G + 8) ≤ T ∧
    2 * C ≤ divisorSum pre - number pre) &&
  b.slots.all Slot.fixed &&
  data.ok (number pre) (divisorSum pre - number pre) &&
  lowDensityOk data.seed C G &&
  knownTailLiftOk C G pre (fs.drop k) &&
  (List.range C).all (λ E ↦ decide (E = 0) || bits.testBit E ||
    decide ((s - E) % D ≠ 0 ∧ (q < b.next ∨ q % 2 = 0 ∨ B ≤ u * q ^ 2 ∨
      s + E * (q - 1) < (2 * u - D * q) * q ^ 2)))

private theorem coordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have n4 : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, n4, ih (λ t ht ↦ hf t (Qg _ ht))]

theorem lastPrimeBoxOk_closes {B G k : ℕ} {b : Box}
    (a6 : lastPrimeBoxOk B b G k = true) : b.ClosedBelow B := by
  dsimp only [lastPrimeBoxOk] at a6
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at a6
  obtain ⟨⟨⟨⟨⟨⟨hu, hG, hC, hD, hr, g9, k6⟩, e7⟩, c6⟩, s2⟩, a3⟩, d5⟩ := a6
  intro xs ys ⟨a8, htailFit, c1⟩ hv hB hw b1
  have i0 : xs = b.minimum := coordinates_eq_of_fixed a8 e7
  subst xs
  have o2 : ys.length = 1 := c1.trans hr
  obtain ⟨⟨p, a⟩, rfl⟩ : ∃ y : ℕ × ℕ, ys = [y] := by
    cases ys with
    | nil => simp at o2
    | cons y rest =>
      have he : rest = [] := Q6.mp (by simpa using o2)
      exact ⟨y, by rw [he]⟩
  obtain ⟨ek, s9, hp, a0, ha, _⟩ := htailFit
  have g7 : number (b.minimum ++ [(p, a)]) = number b.minimum * p ^ a := by
    rw [number_append, number_cons]
    simp only [show number [] = 1 from rfl, mul_one]
  rw [g7] at hB hw b1
  have s6 := primeCoordinates_left hv
  have a5 := divisorSum_eq s6
  have y0 := properSum_of_validCoordinates s6
  have b4 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number b.minimum)
  have hc : (number b.minimum).Coprime p := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hp s6.1 λ x hx ↦
      ((Qr.mp hv.2).2.2 x hx (p, a) (by simp)).ne.symm
  obtain ⟨a4, b6, g6⟩ :=
    prefixCoverFromData s6 c6 k6 hC hG s2 a3
  rw [← y0] at a4 g9
  have c0 : 2 ≤ number b.minimum - ∑ d ∈ (number b.minimum).properDivisors, d := by
    rw [a5, b4] at hD
    omega
  refine lastPrime_not_weird_of_small_excess_check hu hp s9 hc ha hB b1 hC hG
    g9 c0 a4 ((lowDensityOk_sound b6 s2).mono g6) ?_ hw
  dsimp only
  intro E py r6
  obtain h0 | m5 | ⟨n1, a9⟩ :=
    (by
      have h := d5 E (Za.mpr r6)
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h :
        E = 0 ∨ (subsetBits (buildCentralCover (b.minimum.take k)).seed).testBit E = true ∨
          ((divisorSum b.minimum - E) % (2 * number b.minimum - divisorSum b.minimum) ≠ 0 ∧ _))
  · omega
  · obtain ⟨t, ht, a5⟩ := testBit_subsetBits b6 m5
    exact Or.inl ⟨t, ht.trans g6, a5⟩
  · rw [← a5]
    refine Or.inr ⟨n1, ?_⟩
    rcases a9 with h | h | h | h
    · exact Or.inl (λ he ↦ (h.not_ge (he ▸ ek)).elim)
    · refine Or.inl λ he ↦ ?_
      obtain ⟨i, hi⟩ := a0
      rw [← he] at h
      omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)


set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
/-- This core admits a size-compatible square of the last prime. The
low-excess identity excludes it without enumerating larger powers. -/
theorem fangLastPrimeRepeatedPilot_closed :
    (⟨[⟨5, 2, true⟩, ⟨7, 1, true⟩, ⟨11, 1, true⟩, ⟨13, 2, true⟩,
       ⟨17, 2, true⟩, ⟨19, 2, true⟩, ⟨23, 1, true⟩, ⟨53, 1, true⟩],
       433, 1⟩ : Box).ClosedBelow (10 ^ 21) :=
  lastPrimeBoxOk_closes (G := 4) (k := 5) (by decide +kernel)


end OddWeirdSubproblems

/-! Add a terminal box certificate to the parity-enabled bounded stream. -/

namespace OddWeirdSubproblems

private def readLastPrimePruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  -- An overlong encoding of zero is outside the ordinary palette stream.
  | 128 :: 0 :: tail => do
    let (G, tail) ← readVarNat 64 tail
    let (k, tail) ← readVarNat 64 tail
    if lastPrimeBoxOk B b G k then some (true, tail) else none
  | _ => (boundedPalettePruningWith true).verify b data

def lastPrimePruning (B : ℕ) : BoundedBranchPruning B where
  verify := readLastPrimePruning B
  sound := by
    intro b data tail h
    unfold readLastPrimePruning at h
    split at h
    · obtain ⟨⟨G, rest⟩, _, he⟩ := Qa.mp h
      obtain ⟨⟨k, remaining⟩, _, he⟩ := Qa.mp he
      dsimp only at he
      split at he
      · exact lastPrimeBoxOk_closes ‹_›
      · contradiction
    · exact closedBelow_of_closed ((boundedPalettePruningWith true).sound h) B

def checkLastPrimeBlock (B : ℕ) : ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockWithPruning fangOddSplit true B (lastPrimePruning B)

theorem checkLastPrimeBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (c5 : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (a2 : 1 < b.next) (a0 : Odd b.next)
    (hc : checkLastPrimeBlock B fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes c5 fuel count value a2 a0 hc


end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def splitPivot {α : Type} : List α → ℕ → Option (List α × α × List α)
  | [], _ => none
  | a :: as, 0 => some ([], a, as)
  | a :: as, i + 1 =>
    (splitPivot as i).map λ (left, pivot, right) ↦ (a :: left, pivot, right)

private theorem splitPivot_rel {α β : Type} {rel : α → β → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ rel as bs) (i : ℕ)
    {left : List α} {s : α} {right : List α}
    (hs : splitPivot as i = some (left, s, right)) :
    as = left ++ s :: right ∧
      ∃ ys x zs, bs = ys ++ x :: zs ∧ List.Forall₂ rel left ys ∧
        rel s x ∧ List.Forall₂ rel right zs := by
  induction h generalizing i left s right with
  | nil => simp [splitPivot] at hs
  | @cons a b as bs o1 ko ih =>
    cases i with
    | zero =>
      simp only [splitPivot, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, [], b, bs, rfl, .nil, o1, ko⟩
    | succ i =>
      cases hp : splitPivot as i with
      | none => simp [splitPivot, hp] at hs
      | some triple =>
        obtain ⟨ls, p, rs⟩ := triple
        simp only [splitPivot, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        obtain ⟨ol, ys, x, zs, og, hy, hx, hz⟩ := ih i hp
        exact ⟨congrArg (List.cons a) ol, b :: ys, x, zs,
          congrArg (List.cons b) og, .cons o1 hy, hx, hz⟩

private def capCoordinates (room : ℕ) (left : List Slot) (pivot : Slot) (right : List Slot)
    (raise : ℕ) : Coordinates :=
  left.map (exponentCapSlot room) ++
    (pivot.prime, pivot.exponent + raise) :: right.map (exponentCapSlot room)

def capNonabundant (cs : Coordinates) : Bool :=
  decide (divisorSum cs ≤ 2 * number cs)

/-- Split the exponent increment at the selected old or ranked fresh slot.
The lower case caps the pivot at `threshold - 1`. The upper case charges
`pivot.prime ^ threshold` against the room available to the other slots. -/
def jointExponentCapOk (B : ℕ) (b : Box) (i threshold : ℕ) : Bool :=
  match splitPivot (exponentCapSlots b) i with
  | none => false
  | some (left, pivot, right) =>
    let room := exponentBudget B b
    (decide (0 < threshold ∧ threshold ≤ Nat.log pivot.prime room) && !pivot.fixed) &&
      capNonabundant (capCoordinates room left pivot right (threshold - 1)) &&
      capNonabundant (capCoordinates (room / pivot.prime ^ threshold) left pivot right
        (Nat.log pivot.prime room))

/-- Evaluate the extra powers at the ranked floors before charging the size budget. -/
def exponentCost : List Slot → Coordinates → ℕ
  | s :: ss, x :: xs => s.prime ^ (x.2 - s.exponent) * exponentCost ss xs
  | _, _ => 1

theorem cost_pos_and_bound {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ 0 < exponentCost ss xs ∧
      number (ss.map Slot.minimum) * exponentCost ss xs ≤ number xs := by
  induction h with
  | nil => decide
  | @cons s x ss xs hx h ih =>
    have hp : 0 < s.prime := Q7.trans hx.1
    have he := hx.2.2.1
    obtain ⟨hm, hc, c2⟩ := ih
    simp only [List.map_cons, number_cons, Slot.minimum, exponentCost]
    refine ⟨Qm (Q1 hp _) hm, Qm (Q1 hp _) hc, ?_⟩
    calc
      s.prime ^ s.exponent * number (ss.map Slot.minimum) *
          (s.prime ^ (x.2 - s.exponent) * exponentCost ss xs) =
        (s.prime ^ s.exponent * s.prime ^ (x.2 - s.exponent)) *
          (number (ss.map Slot.minimum) * exponentCost ss xs) := by ac_rfl
      _ = s.prime ^ x.2 * (number (ss.map Slot.minimum) * exponentCost ss xs) := by
        rw [← ZP, QN he]
      _ ≤ _ := Qj (QU hx.2.1 _) c2

def indexProduct (cs : Coordinates) : ℚ :=
  (cs.map λ x ↦ index x.1 x.2).prod

theorem indexProduct_cap {ss : List Slot} {xs : Coordinates} {room : ℕ}
    (hf : List.Forall₂ NumericalFit ss xs) (hc : exponentCost ss xs ≤ room) :
    indexProduct xs ≤ indexProduct (ss.map (exponentCapSlot room)) := by
  induction hf with
  | nil => exact le_rfl
  | @cons s x ss xs hx hf ih =>
    obtain ⟨_, ht, _⟩ := cost_pos_and_bound hf
    have hp : 0 < s.prime := Q7.trans hx.1
    have hd : 0 < s.prime ^ (x.2 - s.exponent) := Q1 hp _
    change s.prime ^ (x.2 - s.exponent) * exponentCost ss xs ≤ room at hc
    have g8 := (Qo _ ht).trans hc
    have a3 := (Qs _ hd).trans hc
    have he : x.2 ≤ (exponentCapSlot room s).2 := by
      cases hs : s.fixed
      · have hl := Zr hx.1 g8
        have he := hx.2.2.1
        simp only [exponentCapSlot, hs, Bool.false_eq_true, if_false]
        omega
      · simpa [exponentCapSlot, hs] using (hx.2.2.2 hs).ge
    simp only [indexProduct, List.map_cons, List.prod_cons]
    exact QY (index_le_of_numericalFit hx he) (ih a3)
      (coordinate_prod_nonneg xs) (index_nonneg _ _)

private theorem cost_append {ls rs : List Slot} {ys zs : Coordinates}
    (h : List.Forall₂ NumericalFit ls ys) :
    exponentCost (ls ++ rs) (ys ++ zs) = exponentCost ls ys * exponentCost rs zs := by
  induction h with
  | nil => simp [exponentCost]
  | cons hx _ ih => simp only [List.cons_append, exponentCost, ih, Nat.mul_assoc]

private theorem jointCaps_sound {B : ℕ} {b : Box} {xs ys : Coordinates} {i threshold : ℕ}
    (b9 : 1 < b.next) (a0 : Odd b.next)
    (a8 : b.Matches xs ys) (a7 : number (xs ++ ys) < B)
    (c7 : jointExponentCapOk B b i threshold = true) :
    ∃ cs, indexProduct (xs ++ ys) ≤ indexProduct cs ∧ capNonabundant cs = true := by
  cases hp : splitPivot (exponentCapSlots b) i with
  | none => simp [jointExponentCapOk, hp] at c7
  | some triple =>
    obtain ⟨left, pivot, right⟩ := triple
    simp only [jointExponentCapOk, hp, Bool.and_eq_true, decide_eq_true_eq] at c7
    obtain ⟨⟨⟨⟨ht, _⟩, _⟩, a2⟩, f7⟩ := c7
    have hf := numericalFit_of_matches b9 a0 a8
    obtain ⟨e3, before, actual, after, x4, hb, hx, ha⟩ := splitPivot_rel hf i hp
    let room := exponentBudget B b
    have z1 : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ room := by
      obtain ⟨k0, _, c2⟩ := cost_pos_and_bound hf
      apply (QG (exponentCapSlots_minimum_eq b ▸ k0)).2
      rw [← exponentCapSlots_minimum_eq, Nat.mul_comm]
      exact c2.trans (by omega)
    let w := pivot.prime ^ (actual.2 - pivot.exponent)
    let l := exponentCost left before
    let r := exponentCost right after
    have r0 : l * w * r ≤ room := by
      simpa only [e3, x4, cost_append hb, exponentCost, Nat.mul_assoc, w, l, r] using z1
    have y5 : 0 < l := (cost_pos_and_bound hb).2.1
    have x9 : 0 < r := (cost_pos_and_bound ha).2.1
    have t0 : 0 < pivot.prime := Q7.trans hx.1
    have bj : 0 < w := Q1 t0 _
    have cy : l ≤ room := (Qo _ bj).trans
      ((Qo _ x9).trans r0)
    have cr : r ≤ room := (Qs _ (Qm y5 bj)).trans r0
    have dp : w ≤ room := (Qs _ y5).trans
      ((Qo _ x9).trans r0)
    have v9 (R e : ℕ) (hl : l ≤ R) (hr : r ≤ R)
        (he : actual.2 ≤ pivot.exponent + e) :
        indexProduct (xs ++ ys) ≤ indexProduct (capCoordinates R left pivot right e) := by
      have y6 := indexProduct_cap hb hl
      have u7 := indexProduct_cap ha hr
      have ei := index_le_of_numericalFit hx he
      rw [x4]
      simp only [capCoordinates, indexProduct, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons] at y6 u7 ⊢
      exact QY y6
        (QY ei u7 (coordinate_prod_nonneg after) (index_nonneg _ _))
        (Qy (index_nonneg _ _) (coordinate_prod_nonneg after))
        (coordinate_prod_nonneg (left.map (exponentCapSlot R)))
    by_cases oh : actual.2 < pivot.exponent + threshold
    · exact ⟨_, v9 room (threshold - 1) cy cr (by omega), a2⟩
    · have k7     : pivot.prime ^ threshold ≤ w := Ql t0  (by omega)
      have s3      : pivot.prime ^ threshold * (l * r) ≤ room := by
        calc
          pivot.prime ^ threshold * (l * r) ≤ w * (l * r) :=
            Qc _ k7
          _ = l * w * r := by ac_rfl
          _ ≤ room := r0
      have q5 : l * r ≤ room / pivot.prime ^ threshold :=
        (QG (Q1 t0 _)).2 (by rw [Nat.mul_comm]; exact s3)
      have ev : actual.2 - pivot.exponent ≤ Nat.log pivot.prime room :=
        Nat.le_log_of_pow_le hx.1 dp
      have b7 := hx.2.2.1
      exact ⟨_, v9 _ (Nat.log pivot.prime room)
        ((Qo _ x9).trans q5)
        ((Qs _ y5).trans q5) (by omega), f7⟩

/-- A successful shared exponent cap excludes every abundant member of the box
below the supplied cutoff. -/
theorem jointExponentCapOk_closes {b : Box} {B i threshold : ℕ}
    (b9 : 1 < b.next) (a0 : Odd b.next)
    (c7 : jointExponentCapOk B b i threshold = true) : b.ClosedBelow B := by
  intro xs ys a1 d3 a7 hw _
  obtain ⟨cs, d7, n3⟩ := jointCaps_sound b9 a0 a1 a7 c7
  unfold indexProduct at d7
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq d3, ← Nat.abundancyIndex] at d7
  have hc : (divisorSum cs : ℚ) ≤ 2 * number cs := by
    exact_mod_cast (Q4 n3 : divisorSum cs ≤ 2 * number cs)
  have hz : (0 : ℚ) ≤ number cs := by positivity
  have m6 : (divisorSum cs : ℚ) / number cs ≤ 2 := by
    refine (QZ hc hz).trans ?_
    by_cases h0 : (number cs : ℚ) = 0 <;> simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (d7.trans m6)

end OddWeirdSubproblems

/-! A bounded stream certificate can close a box by splitting its exponent budget. -/

namespace OddWeirdSubproblems

private def readJointExponentPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  -- An overlong encoding of one is reserved for the joint budget check.
  | 129 :: 0 :: tail => do
    let (i, tail) ← readVarNat 64 tail
    let (threshold, tail) ← readVarNat 64 tail
    if 1 < b.next ∧ Odd b.next ∧ jointExponentCapOk B b i threshold = true then
      some (true, tail)
    else none
  | _ => (lastPrimePruning B).verify b data

def jointExponentPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readJointExponentPruning B
  sound := by
    intro b data tail h
    unfold readJointExponentPruning at h
    split at h
    · obtain ⟨⟨i, rest⟩, _, he⟩ := Qa.mp h
      obtain ⟨⟨threshold, remaining⟩, _, he⟩ := Qa.mp he
      dsimp only at he
      split at he
      · rename_i c7
        exact jointExponentCapOk_closes c7.1 c7.2.1 c7.2.2
      · contradiction
    · exact (lastPrimePruning B).sound h

def checkJointExponentBlock (B : ℕ) : ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockWithPruning fangOddSplit true B (jointExponentPruning B)

theorem checkJointExponentBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (c5 : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (a2 : 1 < b.next) (a0 : Odd b.next)
    (hc : checkJointExponentBlock B fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes c5 fuel count value a2 a0 hc


end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem twoTail_factorization {u s p q E : ℕ}
    (hp : s * (p + 1) < 2 * (u * p)) (hq : s * (q + 1) < 2 * (u * q))
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    let δ := 2 * u - s
    let x := δ * p - s
    let y := δ * q - s
    0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E := by
  dsimp only
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  change 0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E
  have hs : s < 2 * u := by
    by_contra! h
    have hm := Qc p h
    rw [Nat.mul_add] at hp
    nlinarith [hm]
  have hδ : δ + s = 2 * u := Qd hs.le
  have k3 {r : ℕ} (hr : s * (r + 1) < 2 * (u * r)) : s < δ * r := by
    have e6 := congrArg (· * r) hδ
    rw [Nat.add_mul] at e6
    rw [Nat.mul_add, Nat.mul_one] at hr
    nlinarith
  have jg := k3 hp
  have bh := k3 hq
  have hx : x + s = δ * p := Qd jg.le
  have hy : y + s = δ * q := Qd bh.le
  have pc : x * y + δ * E = 2 * u * s := by
    zify at hδ hx hy he ⊢
    linear_combination
      - (δ : ℤ) * he + ((δ : ℤ) * p * q + s) * hδ +
      (y : ℤ) * hx + ((δ : ℤ) * p - s) * hy
  exact ⟨Q5 hs, Q5 jg, Q5 bh, by omega⟩

/-- For a primitive abundant completion by two new primes of exponent one,
each specified excess restricts the smaller prime to the divisors of one integer. -/
theorem twoTail_dvd_of_excess {u p q E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (c4 : p < q)
    (j6 : u.Coprime p) (j4 : u.Coprime q)
    (j5 : (u * p).Deficient) (r2 : (u * q).Deficient)
    (he : (∑ d ∈ (u * p * q).divisors, d) = 2 * (u * p * q) + E) :
    let s := ∑ d ∈ u.divisors, d
    let δ := 2 * u - s
    let x := δ * p - s
    let K := 2 * u * s - δ * E
    0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
      p = (x + s) / δ ∧ q = (K / x + s) / δ := by
  let s := ∑ d ∈ u.divisors, d
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  let K := 2 * u * s - δ * E
  change 0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
    p = (x + s) / δ ∧ q = (K / x + s) / δ
  have primeSum {r : ℕ} (hr : r.Prime) : (∑ d ∈ r.divisors, d) = r + 1 := by
    simpa [QP, QA] using
      (Qv (k := 1) (f := id) hr)
  have factor {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) :
      (∑ d ∈ (u * r).divisors, d) = s * (r + 1) := by
    rw [hc.sum_divisors_mul, primeSum hr]
  have reduced {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) (hd : (u * r).Deficient) :
      s * (r + 1) < 2 * (u * r) := by
    rw [← factor hr hc, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hd
    omega
  have e6 : (u * p).Coprime q := j4.mul_left (hp.coprime_iff_not_dvd.mpr
    λ hd ↦ hp.ne_one (((QS hq).mp hd).resolve_right c4.ne))
  rw [e6.sum_divisors_mul, factor hp j6, primeSum hq] at he
  obtain ⟨hδ, hx, hy, z3⟩ :=
    twoTail_factorization (reduced hp j6 j5) (reduced hq j4 r2) he
  change 0 < x at hx
  change 0 < y at hy
  change x * y = K at z3
  have i0 : x + s = δ * p := Qd (ZR hx).le
  have p7 : y + s = δ * q := Qd (ZR hy).le
  refine ⟨hδ, hx, z3 ▸ Qm hx hy, ⟨y, z3.symm⟩, ?_, ?_, ?_⟩
  · rw [← z3]
    exact Qb x (ZM (Qb δ c4.le) s)
  · rw [i0, Nat.mul_comm δ p, Zu _ hδ]
  · rw [← z3, Nat.mul_comm x y, Zu _ hx, p7, Nat.mul_comm δ q,
      Zu _ hδ]


/-- Cover the central excesses by divisors and test only the missing low excesses
using the two-prime factorization. -/
theorem twoTail_not_weird_of_cover_and_remainders {u p q C : ℕ}
    (hp : p.Prime) (hq : q.Prime) (c4 : p < q)
    (j6 : u.Coprime p) (j4 : u.Coprime q)
    (j5 : (u * p).Deficient) (r2 : (u * q).Deficient)
    (hC : C ≤ u * p * q)
    (a4     : Covered (u * p * q).properDivisors C
      ((∑ d ∈ (u * p * q).properDivisors, d) - C))
    (d5   : let s := ∑ d ∈ u.divisors, d
      let δ := 2 * u - s
      ∀ e, 0 < e → e < C →
        HasSubsetSum (u * p * q).properDivisors e ∨
          (2 * u * s - δ * e) % (δ * p - s) ≠ 0) :
    ¬ (u * p * q).Weird := by
  intro hw
  apply hw.2
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let e := T - n
  change C ≤ n at hC
  change Covered n.properDivisors C (T - C) at a4
  have ha : n < T := hw.1
  have a5 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at a5
  have he : (∑ d ∈ n.divisors, d) = 2 * n + e := by
    rw [a5]
    dsimp [e]
    omega
  have r7      : HasSubsetSum n.properDivisors e := by
    by_cases c9 : e < C
    · rcases d5 e (Q5 ha) c9 with h | h
      · exact h
      · exact (h (Zk
          (twoTail_dvd_of_excess hp hq c4 j6 j4 j5 r2 he).2.2.2.1)).elim
    · exact a4 e (by omega) (by dsimp [e]; omega)
  obtain ⟨t, ht, mn⟩ := r7
  refine ⟨hw.1.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have k3 := QM (f := λ v : ℕ ↦ v) ht
  change (∑ d ∈ n.properDivisors \ t, d) + (∑ d ∈ t, d) = T at k3
  dsimp [e] at mn
  omega


end OddWeirdSubproblems

/-! Bounds and congruences for a primitive abundant completion by two new primes. -/

namespace OddWeirdSubproblems

open Finset

theorem twoTail_sigma {u p q : ℕ} (hp : p.Prime) (hq : q.Prime) (c4 : p < q)
    (j6 : u.Coprime p) (j4 : u.Coprime q) :
    ∑ d ∈ (u * p * q).divisors, d = (∑ d ∈ u.divisors, d) * (p + 1) * (q + 1) := by
  have primeSum {r : ℕ} (hr : r.Prime) : ∑ d ∈ r.divisors, d = r + 1 := by
    simpa [QP, QA] using
      (Qv (k := 1) (f := id) hr)
  have e6 : (u * p).Coprime q := j4.mul_left (hp.coprime_iff_not_dvd.mpr
    λ hd ↦ hp.ne_one (((QS hq).mp hd).resolve_right c4.ne))
  rw [e6.sum_divisors_mul, j6.sum_divisors_mul, primeSum hp, primeSum hq]

theorem twoTail_excess_affine {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hp : s ≤ (2 * u - s) * p)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    (2 * u - s) * p - s ∣ s * (p + 1) - E := by
  have hd := Qd hs
  have hx := Qd hp
  let D := 2 * u - s
  let x := D * p - s
  change D + s = 2 * u at hd
  change x + s = D * p at hx
  have h : x * q + E = s * (p + 1) := by
    zify at hd hx he ⊢
    linear_combination -he + (p * q : ℤ) * hd + (q : ℤ) * hx
  refine ⟨q, ?_⟩
  change s * (p + 1) - E = x * q
  omega

theorem twoTail_excess_congruences {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hu : Odd u) (hp : Odd p) (hq : Odd q)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    E % Nat.gcd (2 * u - s) s = 0 ∧ E % 4 = 2 := by
  let M := Nat.gcd (2 * u - s) s
  have hd : M ∣ 2 * u - s := QR _ _
  have hσ : M ∣ s := Zd _ _
  have t2 : M ∣ 2 * u := Qd hs ▸ Nat.dvd_add hd hσ
  have ox : M ∣ 2 * (u * p * q) := by
    simpa only [Nat.mul_assoc] using
      (t2.trans (Qh _ p)).trans (Qh _ q)
  have ma : M ∣ s * (p + 1) * (q + 1) :=
    (hσ.trans (Qh _ (p + 1))).trans (Qh _ (q + 1))
  have hE : M ∣ E := by
    have b4 := Z2 ma ox
    rwa [he, Nat.add_sub_cancel_left] at b4
  refine ⟨Zk hE, ?_⟩
  have h4 : 4 ∣ s * (p + 1) * (q + 1) := by
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨s * (a + 1) * (b + 1), ?_⟩
    rw [ha, hb]
    ring
  obtain ⟨j, hj⟩ := h4
  obtain ⟨k, hk⟩ := (hu.mul hp).mul hq
  omega

/-- A certificate at the first integer past either endpoint bounds the two
tail primes. Its square bound comes from the factored abundance equation. -/
theorem twoTail_head_le_of_certificate {B u p q E H : ℕ}
    (hp : p.Prime) (hq : q.Prime) (c4 : p < q) (d8 : p + 2 ≤ q)
    (j6 : u.Coprime p) (j4 : u.Coprime q)
    (ff : (u * p).Deficient) (nz : (u * q).Deficient)
    (he : ∑ d ∈ (u * p * q).divisors, d = 2 * (u * p * q) + E)
    (iq : 0 < E) (a7 : u * p * q < B)
    (r3    : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let x := D * (H + 1) - s
      B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x) :
    p ≤ H := by
  by_contra! h
  have f0 : H + 1 ≤ p := h
  rcases r3 with hs | hf
  · exact a7.not_ge (hs.trans (Qj (Qb _ f0)
      ((Qe f0 2).trans d8)))
  · let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    obtain ⟨hD, _, hK, _, mo, _, _⟩ := twoTail_dvd_of_excess hp hq c4 j6 j4 ff nz he
    have hx : D * (H + 1) - s ≤ D * p - s :=
      Nat.sub_le_sub_right (Qb D f0) s
    have d7 := hf.trans ((Qj hx hx).trans mo)
    have jy : 0 < D * E := Qm hD iq
    change 0 < 2 * u * s - D * E at hK
    change 2 * u * s ≤ 2 * u * s - D * E at d7
    omega

theorem twoTail_larger_le_of_certificate {B u s p q E L Q : ℕ}
    (a2 : L ≤ p) (c4 : p < q) (hs : s ≤ 2 * u)
    (hL : s < (2 * u - s) * L) (hE : 0 < E) (a7 : u * p * q < B)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E)
    (r3    : B ≤ u * L * (Q + 1) ∨
      s * (L + 1) ≤ ((2 * u - s) * L - s) * (Q + 1)) :
    q ≤ Q := by
  by_contra! h
  have hq : Q + 1 ≤ q := h
  rcases r3 with kc | hr
  · exact a7.not_ge (kc.trans (Qj (Qb _ a2) hq))
  · let D := 2 * u - s
    let x := D * L - s
    let y := D * q - s
    have mf : s ≤ D * q :=
      (Nat.le_of_lt hL).trans (Qb D (a2.trans c4.le))
    have hD : D + s = 2 * u := Qd hs
    have hx : x + s = D * L := Qd hL.le
    have hy : y + s = D * q := Qd mf
    have v8 := hr.trans (Qb x hq)
    change s * (L + 1) ≤ x * q at v8
    have y6 : s * (q + 1) ≤ y * L := by
      zify at v8 hx hy ⊢
      linear_combination v8 + (q : ℤ) * hx - (L : ℤ) * hy
    have u7 : y * p + E = s * (q + 1) := by
      zify at he hD hy ⊢
      linear_combination -he + (p * q : ℤ) * hD + (p : ℤ) * hy
    have t3 := Qb y a2
    omega

/-- The small-excess test needs to cover only the attainable congruence classes.
The final-prime equation forces divisibility at the actual head prime. -/
theorem twoTail_not_weird_of_filtered_band {u p q C : ℕ}
    (hp : p.Prime) (hq : q.Prime) (c4 : p < q)
    (j6 : u.Coprime p) (j4 : u.Coprime q)
    (z5 : Odd u) (n5 : Odd p) (w6 : Odd q)
    (j5 : (u * p).Deficient) (hC : C ≤ u * p * q)
    (a4     : Covered (u * p * q).properDivisors C
      ((∑ d ∈ (u * p * q).properDivisors, d) - C))
    (d5   : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      ∀ E, 0 < E → E < C → E % (Nat.gcd D s) = 0 → E % 4 = 2 →
        HasSubsetSum u.properDivisors E ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0) :
    ¬ (u * p * q).Weird := by
  intro hw
  apply hw.2
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change C ≤ n at hC
  change Covered n.properDivisors C (T - C) at a4
  have ha : n < T := hw.1
  have hE : 0 < E := Q5 ha
  have he : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [← twoTail_sigma hp hq c4 j6 j4, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have c0   : s * (p + 1) < 2 * (u * p) := by
    have a5 := j6.sum_divisors_mul
    have z9 : ∑ d ∈ p.divisors, d = p + 1 := by
      simpa [QP, QA] using
        (Qv (k := 1) (f := id) hp)
    change (∑ d ∈ (u * p).divisors, d) = s * (∑ d ∈ p.divisors, d) at a5
    rw [z9, Nat.sum_divisors_eq_sum_properDivisors_add_self] at a5
    change (∑ d ∈ (u * p).properDivisors, d) < u * p at j5
    omega
  have hs : s ≤ 2 * u := by
    by_contra! h
    have hh := Qc p h.le
    rw [Nat.mul_add] at c0
    nlinarith
  have nd : s ≤ D * p := by
    have hh := congrArg (· * p) (Qd hs)
    change (D + s) * p = (2 * u) * p at hh
    rw [Nat.add_mul] at hh
    rw [Nat.mul_add, Nat.mul_one] at c0
    nlinarith
  have r7      : HasSubsetSum n.properDivisors E := by
    by_cases r6 : E < C
    · obtain ⟨i9, h4⟩ := twoTail_excess_congruences hs z5 n5 w6 he
      rcases d5 E hE r6 i9 h4 with ⟨t, ht, a5⟩ | n1
      · exact ⟨t, ht.trans (properDivisors_subset_of_dvd hw.1.pos
          ⟨p * q, by simp [n, Nat.mul_assoc]⟩), a5⟩
      · exact (n1 (Zk (twoTail_excess_affine hs nd he))).elim
    · exact a4 E (by omega) (by dsimp [E]; omega)
  obtain ⟨t, ht, a5⟩ := r7
  refine ⟨hw.1.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have k3 := QM (f := λ v : ℕ ↦ v) ht
  change (∑ d ∈ n.properDivisors \ t, d) + (∑ d ∈ t, d) = T at k3
  dsimp [E] at a5
  omega


end OddWeirdSubproblems

/-! Verify endpoint lifts and the finite low-excess test for two fresh primes. -/

namespace OddWeirdSubproblems

open Finset

def twoTailHoles (C M bits : ℕ) : List ℕ :=
  (List.range C).filter λ E ↦ decide (E % M = 0 ∧ E % 4 = 2) && !bits.testBit E

def twoTailRemaindersOk (s D L H C bits : ℕ) : Bool :=
  (twoTailHoles C (Nat.gcd D s) bits).all λ E ↦
    (List.range ((H - L) / 2 + 1)).all λ i ↦
      let p := L + 2 * i
      decide ((s * (p + 1) - E) % (D * p - s) ≠ 0)

private theorem liftPairOk_of_endpoints {fs : Coordinates} {L H Q C G p q : ℕ}
    (hC : 0 < C) (hs : number fs ≤ divisorSum fs)
    (k8 : L ≤ p) (p5 : p ≤ H) (u9 : q ≤ Q) (c4 : p < q) (hp : 0 < p)
    (g8 : H * G + 2 * C ≤ divisorSum fs - number fs + 1)
    (a7 : number fs + 2 * C ≤ (L + 1) * (divisorSum fs - number fs) + 1)
    (a3 : Q * G + 2 * C ≤ L * (divisorSum fs - number fs) + divisorSum fs + 1) :
    knownTailLiftOk C G fs [(p, 1), (q, 1)] = true := by
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  have a5 : T + u = s := Qd hs
  have e6 := congrArg (· * p) a5
  rw [Nat.add_mul] at e6
  have hT : s * (1 + p) - u * p = p * T + s := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p T]
    omega
  have fa : p * G + 2 * C ≤ T + 1 :=
    (Qe (Qc G p5) _).trans g8
  have u4 : u + 2 * C ≤ (p + 1) * T + 1 :=
    a7.trans (Qe (Qc T (Zf k8)) 1)
  change Q * G + 2 * C ≤ L * T + s + 1 at a3
  have u0     : q * G + 2 * C ≤ p * T + s + 1 :=
    (Qe                   (Qc                   G u9) _).trans
      (a3.trans    (by
        have hm := Qc T k8
        omega))
  let loss := 2 * C - 1
  have pj : loss + 1 = 2 * C := by dsimp [loss]; omega
  have z7 : u + loss ≤ (p + 1) * T := by omega
  have h8 := Qb p z7
  rw [Nat.mul_add, Nat.mul_comm p u] at h8
  have ft := Qs loss hp
  have ef     : u * p + 2 * C ≤ (q + 1) * (p * T + s) + 1 := by
    have g2    : p * ((p + 1) * T) ≤ (q + 1) * (p * T + s) := by
      calc
        p * ((p + 1) * T) = (p + 1) * (p * T) := by ac_rfl
        _ ≤ (q + 1) * (p * T + s) :=
          Qj (Zf c4.le) (QQ _ _)
    omega
  simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
  refine ⟨⟨fa, u4⟩, ?_⟩
  rw [number_append, divisorSum_append]
  rw [show number [(p, 1)] = p by simp [number],
    show divisorSum [(p, 1)] = 1 + p by simp [divisorSum, powerSum]]
  change (q * G + 2 * C ≤ s * (1 + p) - u * p + 1 ∧
    u * p + 2 * C ≤ (q + 1) * (s * (1 + p) - u * p) + 1)
  rw [hT]
  exact ⟨u0, ef⟩

/-- The exact head belongs to the checked odd progression. Either its excess
was in the seed, or the corresponding matrix entry rejects it. -/
theorem twoTailRemaindersOk_sound {s D L H C p : ℕ} {seed : List ℕ}
    (hL : Odd L) (hp : Odd p) (k8 : L ≤ p) (p5 : p ≤ H)
    (a6 : twoTailRemaindersOk s D L H C (subsetBits seed) = true) :
    ∀ E < C, E % Nat.gcd D s = 0 → E % 4 = 2 →
      (subsetBits seed).testBit E = true ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0 := by
  intro E r6 i9 h4
  by_cases m5 : (subsetBits seed).testBit E = true
  · exact Or.inl m5
  right
  have hE : E ∈ twoTailHoles C (Nat.gcd D s) (subsetBits seed) := by
    simp [twoTailHoles, List.mem_filter, r6, i9, h4, m5]
  let i := (p - L) / 2
  have hi : L + 2 * i = p := by
    obtain ⟨a, ha⟩ := hL
    obtain ⟨b, hb⟩ := hp
    dsimp [i]
    omega
  have ij : i ∈ List.range ((H - L) / 2 + 1) := by
    apply Za.mpr
    dsimp [i]
    omega
  unfold twoTailRemaindersOk at a6
  have check := Z0.mp (Z0.mp a6 E hE) i ij
  exact Q4 (by simpa only [hi] using check)

/-- Once the two exponents are known to be one, lift from the core and
discharge the small excesses by the same seed and affine remainders. -/
theorem twoTail_no_weird_of_prefix_band {b : Box} {L H Q G k p q : ℕ}
    (o7 : PrimeCoordinates b.minimum)
    (f8 : PrimeCoordinates (b.minimum ++ [(p, 1), (q, 1)]))
    (j6 : (number b.minimum).Coprime p) (j4 : (number b.minimum).Coprime q)
    (z5 : Odd (number b.minimum)) (hL : Odd L)
    (hp : p.Prime) (hq : q.Prime) (n5 : Odd p) (w6 : Odd q)
    (k8 : L ≤ p) (p5 : p ≤ H) (u9 : q ≤ Q) (c4 : p < q)
    (j5 : (number b.minimum * p).Deficient) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    let C := data.low
    let u := number b.minimum
    let s := divisorSum b.minimum
    let T := s - u
    0 < C → 0 < G → C ≤ u → 2 * C ≤ divisorSum pre - number pre →
    H * G + 2 * C ≤ T + 1 → u + 2 * C ≤ (L + 1) * T + 1 →
    Q * G + 2 * C ≤ L * T + s + 1 →
    data.ok (number pre) (divisorSum pre - number pre) = true →
    lowDensityOk data.seed C G = true → knownTailLiftOk C G pre (b.minimum.drop k) = true →
    twoTailRemaindersOk s (2 * u - s) L H C (subsetBits data.seed) = true →
    ¬ (u * p * q).Weird := by
  intro pre data C u s T hC hG fq f5 g8 a7 a3 c6 g5 m0 n1
  have a5 := properSum_of_validCoordinates o7
  have hs : u ≤ s := by
    have s8 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    rw [← divisorSum_eq o7] at s8
    change s = _ at s8
    omega
  obtain ⟨a4, b6, g6⟩ :=
    prefixCoverFromData o7 c6 f5 hC hG g5 m0
  have kq : 2 * C ≤ ∑ d ∈ u.properDivisors, d := by
    have hp := primeCoordinates_left ((Zp k b.minimum).symm ▸ o7 :
      PrimeCoordinates (b.minimum.take k ++ b.minimum.drop k))
    have c8 : number pre ∣ u := by
      dsimp only [u, pre]
      conv_rhs => rw [← Zp k b.minimum, number_append]
      exact Qh _ _
    have b4 := properDivisors_subset_of_dvd (number_pos o7.1) c8
    have c9 := properSum_of_validCoordinates hp
    exact (c9.symm ▸ f5).trans (Qq b4)
  have hd := (lowDensityOk_sound b6 g5).mono g6
  have cv := liftPairOk_of_endpoints hC hs k8 p5 u9 c4 hp.pos g8 a7 a3
  have r1 := knownTailLiftOk_sound f8 hC hG kq hd
    (a5.symm ▸ a4) cv
  have g7 : number (b.minimum ++ [(p, 1), (q, 1)]) = u * p * q := by
    rw [number_append]
    simp only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one,
      Nat.mul_assoc, u]
  rw [g7] at r1
  apply twoTail_not_weird_of_filtered_band hp hq c4 j6 j4 z5 n5 w6 j5
    (fq.trans ((Qo _ hp.pos).trans (Qo _ hq.pos)))
    r1
  dsimp only
  rw [← divisorSum_eq o7]
  intro E hE r6 hM h4
  rcases twoTailRemaindersOk_sound hL n5 k8 p5 n1 E r6 hM h4 with m5 | hn
  · obtain ⟨t, ht, a5⟩ := testBit_subsetBits b6 m5
    exact Or.inl ⟨t, ht.trans g6, a5⟩
  · exact Or.inr hn


end OddWeirdSubproblems

/-! Certify a whole two-prime box below a strict size cutoff. -/

namespace OddWeirdSubproblems

open Finset

def twoTailStart (b : Box) : ℕ :=
  firstAllowedOdd (max b.next (nextThreshold b)) 32

private theorem twoTailStart_odd {b : Box} (a0 : Odd b.next) : Odd (twoTailStart b) := by
  unfold twoTailStart
  apply firstAllowedOdd_odd _ 32
  rcases le_total b.next (nextThreshold b) with h | h
  · simpa only [ZD h] using nextThreshold_odd b
  · simpa only [ZJ h] using a0

private theorem closeBelow_twoTailStart {B : ℕ} {b : Box}
    (hr : b.remaining = 2) (a0 : Odd b.next) (c0 : divisorSum b.minimum < 2 * number b.minimum)
    (h : ({b with next := twoTailStart b} : Box).ClosedBelow B) : b.ClosedBelow B := by
  rcases b with ⟨ss, start, r⟩
  change r = 2 at hr
  subst r
  apply closeBelow_jump_next h
  intro p u3 b0 hp n5
  let b : Box := ⟨ss, start, 2⟩
  have x6 : p < nextThreshold b := by
    by_contra! hn
    have b7 : Odd (max b.next (nextThreshold b)) := by
      rcases le_total b.next (nextThreshold b) with hh | hh
      · simpa only [ZD hh] using nextThreshold_odd b
      · simpa only [ZJ hh] using a0
    exact b0.not_ge (firstAllowedOdd_le_prime b7 n5 hp (max_le u3 hn) 32)
  apply closedBelow_of_closed
  apply close_nondeficient_squarefree_prefix (by decide)
  have c2 := threshold_odd_product_le n5 x6 c0
  have b3 := congrArg (· * p) (Qd c0.le)
  let m := number (ss.map Slot.minimum)
  let s := divisorSum (ss.map Slot.minimum)
  change (2 * m - s) * p ≤ s at c2
  change ((2 * m - s) + s) * p = (2 * m) * p at b3
  change 2 * m * p ≤ s * (1 + p)
  rw [Nat.add_mul] at b3
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem bandCoordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have n4 : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, n4, ih (λ t ht ↦ hf t (Qg _ ht))]

private theorem twoTail_exponents_eq_one {B u L p q a e low : ℕ}
    (hL : L ≤ p) (c4 : p + 2 ≤ q) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (he : 0 < e) (g0 : low ≤ p * q)
    (c2 : B ≤ u * low * L) (a7 : u * p ^ a * q ^ e < B) :
    a = 1 ∧ e = 1 := by
  have a2 : B ≤ u * p * q * L := by
    simpa only [Nat.mul_assoc] using
      c2.trans (Qc L (Qb u g0))
  have z9 : p ≤ p ^ a := by simpa using Ql hp ha
  have mu : q ≤ q ^ e := by simpa using Ql hq he
  constructor
  · by_contra! h
    have bt : p * p ≤ p ^ a := by
      simpa only [pow_two] using Ql hp (show 2 ≤ a by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      calc
        u * p * q * L = u * (p * L) * q := by ac_rfl
        _ ≤ _ := Qj (Qb _
          ((Qb _ hL).trans bt)) mu
    exact a7.not_ge (a2.trans hh)
  · by_contra! h
    have mx : q * q ≤ q ^ e := by
      simpa only [pow_two] using Ql hq (show 2 ≤ e by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      rw [Nat.mul_assoc (u * p) q L]
      exact Qj (Qb _ z9)
        ((Qb _ (hL.trans (by omega : p ≤ q))).trans mx)
    exact a7.not_ge (a2.trans hh)

private def twoTailCoreOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  let u := number b.minimum
  let s := divisorSum b.minimum
  let T := s - u
  let D := 2 * u - s
  let L := b.next
  let least := u * (tailPrimeFloor L b.remaining).prod
  let x := D * (H + 1) - s
  if B ≤ least then true else
    decide (Odd u ∧ s < D * L ∧ B ≤ least * L ∧
      (B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x)) &&
    b.slots.all Slot.fixed &&
    if H < L then true else
      let pre := b.minimum.take k
      let data := buildCentralCover pre
      let C := data.low
      decide (0 < C ∧ 0 < G ∧ C ≤ u ∧ 2 * C ≤ divisorSum pre - number pre ∧
        H * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (L + 1) * T + 1 ∧
        Q * G + 2 * C ≤ L * T + s + 1 ∧
        (B ≤ u * L * (Q + 1) ∨ s * (L + 1) ≤ (D * L - s) * (Q + 1))) &&
      data.ok (number pre) (divisorSum pre - number pre) &&
      lowDensityOk data.seed C G &&
      knownTailLiftOk C G pre (b.minimum.drop k) &&
      twoTailRemaindersOk s D L H C (subsetBits data.seed)

private theorem twoTailCoreOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hr : b.remaining = 2) (a0 : Odd b.next) (c0 : divisorSum b.minimum < 2 * number b.minimum)
    (a6 : twoTailCoreOk B b H Q G k = true) : b.ClosedBelow B := by
  dsimp only [twoTailCoreOk] at a6
  split at a6
  · exact closeBelow_of_ranked_minimum_ge a0 ‹_›
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at a6
  obtain ⟨⟨⟨z5, hL, hforce, hheadCut⟩, hf⟩, r5⟩ := a6
  intro xs ys ⟨a8, ht, c1⟩ hv a7 hw b1
  have i0 : xs = b.minimum := bandCoordinates_eq_of_fixed a8 hf
  subst xs
  have o2 := c1.trans hr
  obtain ⟨p, a, q, e, rfl⟩ : ∃ p a q e, ys = [(p, a), (q, e)] := by
    cases ys with
    | nil => simp at o2
    | cons first ys =>
      obtain ⟨p, a⟩ := first
      cases ys with
      | nil => simp at o2
      | cons second rest =>
        obtain ⟨q, e⟩ := second
        have he : rest = [] := Q6.mp (by simpa using o2)
        exact ⟨p, a, q, e, by rw [he]⟩
  obtain ⟨k8, s9, hp, n5, ha, c4, mw, hq, w6, he, _⟩ := ht
  have g7 : number (b.minimum ++ [(p, a), (q, e)]) =
      number b.minimum * p ^ a * q ^ e := by
    rw [number_append]
    simp only [number_cons, show number [] = 1 from rfl, Nat.mul_one, Nat.mul_assoc]
  rw [g7] at a7 hw b1
  have v5 : (tailPrimeFloor b.next b.remaining).prod ≤ p * q := by
    rw [hr]
    have o8 : TailFits b.next [(p, 1), (q, 1)] :=
      ⟨k8, s9, hp, n5, by decide, c4, mw, hq, w6, by decide, trivial⟩
    have h := tailPrimeFloor_product_le a0 o8 (r := 2) (Nat.le_refl 2)
    simpa only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one] using h
  obtain ⟨rfl, rfl⟩ := twoTail_exponents_eq_one k8 c4 hp.pos hq.pos ha he v5 hforce a7
  simp only [pow_one] at a7 hw b1
  have r9 : p < q := by omega
  have p9 := primeCoordinates_left hv
  let u := number b.minimum
  let s := divisorSum b.minimum
  have hs : s = ∑ d ∈ u.divisors, d := divisorSum_eq p9
  have hu : 0 < u := number_pos p9.1
  have p8 {r : ℕ} (hr : r.Prime) (d0 : (r, 1) ∈ ([(p, 1), (q, 1)] : Coordinates)) :
      u.Coprime r := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hr p9.1 λ x hx ↦
      ((Qr.mp hv.2).2.2 x hx (r, 1) d0).ne.symm
  have j6 := p8 hp (by simp)
  have j4 := p8 hq (by simp)
  have j5 : (u * p).Deficient := by
    apply b1
    exact Nat.mem_properDivisors.mpr ⟨Qh _ _, ZE
      (Qm hu hp.pos) hq.one_lt⟩
  have r2 : (u * q).Deficient := by
    apply b1
    rw [Nat.mul_right_comm u p q]
    exact Nat.mem_properDivisors.mpr ⟨Qh _ _, ZE
      (Qm hu hq.pos) hp.one_lt⟩
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  have ha : n < T := hw.1
  have k0 : 0 < E := Q5 ha
  have x1 : ∑ d ∈ n.divisors, d = 2 * n + E := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have p5 : p ≤ H := twoTail_head_le_of_certificate hp hq r9 c4 j6 j4 j5 r2
    x1      k0   a7    (by
      dsimp only
      rw [← hs]
      exact hheadCut)
  split at r5
  · omega
  simp only [Bool.and_eq_true, decide_eq_true_eq] at r5
  obtain ⟨⟨⟨⟨⟨hC, hG, fq, f5, g8, hsizeLift, a3, htailCut⟩,
    c6⟩, hdens⟩, m0⟩, n1⟩ := r5
  have ay : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [hs, ← twoTail_sigma hp hq r9 j6 j4]
    exact x1
  have u9 := twoTail_larger_le_of_certificate k8 r9 c0.le hL k0 a7 ay htailCut
  exact twoTail_no_weird_of_prefix_band p9 hv j6 j4 z5 a0 hp hq n5 w6
    k8 p5 u9 r9 j5
    hC hG fq f5 g8 hsizeLift a3 c6 hdens m0 n1 hw

/-- The head cutoff is proved from primitivity. At that stronger cutoff, the
ranked product forces the old exponents and both fresh exponents before the
central cover and residual congruence calculation. -/
def twoTailBandOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  decide (b.remaining = 2 ∧ divisorSum b.minimum < 2 * number b.minimum) &&
  twoTailCoreOk B (freezeSizeSlots B {b with next := twoTailStart b}) H Q G k

theorem twoTailBandOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (b9 : 1 < b.next) (a0 : Odd b.next) (a6 : twoTailBandOk B b H Q G k = true) :
    b.ClosedBelow B := by
  simp only [twoTailBandOk, Bool.and_eq_true, decide_eq_true_eq] at a6
  obtain ⟨⟨hr, c0⟩, c7⟩ := a6
  apply closeBelow_twoTailStart hr a0 c0
  have h2 : 1 < twoTailStart b :=
    b9.trans_le ((le_max_left _ _).trans (firstAllowedOdd_ge _ _))
  have ho := twoTailStart_odd a0
  apply freezeSizeSlots_closes h2 ho
  apply twoTailCoreOk_closes (b := freezeSizeSlots B {b with next := twoTailStart b}) hr ho _ c7
  have hm : (freezeSizeSlots B {b with next := twoTailStart b}).minimum = b.minimum := by
    simp only [freezeSizeSlots, Box.minimum, List.map_map]
    rfl
  simpa only [hm] using c0


end OddWeirdSubproblems

/-! Add checked two-tail bands to the bounded arithmetic replay stream. -/

namespace OddWeirdSubproblems

private def readTwoTailPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  | 130 :: 0 :: rest => do
    let (H, rest) ← readVarNat 64 rest
    let (Q, rest) ← readVarNat 64 rest
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if 1 < b.next ∧ Odd b.next ∧ twoTailBandOk B b H Q G k = true then
      some (true, rest)
    else none
  | _ => (jointExponentPruning B).verify b data

def twoTailPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readTwoTailPruning B
  sound := by
    intro b data tail h
    unfold readTwoTailPruning at h
    split at h
    · obtain ⟨⟨H, rest⟩, _, h⟩ := Qa.mp h
      obtain ⟨⟨Q, rest⟩, _, h⟩ := Qa.mp h
      obtain ⟨⟨G, rest⟩, _, h⟩ := Qa.mp h
      obtain ⟨⟨k, rest⟩, _, h⟩ := Qa.mp h
      dsimp only at h
      split at h
      · rename_i a6
        exact twoTailBandOk_closes a6.1 a6.2.1 a6.2.2
      · contradiction
    · exact (jointExponentPruning B).sound h

def checkTwoTailBandBlock (B : ℕ) : ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockWithPruning fangOddSplit true B (twoTailPruning B)

theorem checkTwoTailBandBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (c5 : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (a2 : 1 < b.next) (a0 : Odd b.next)
    (hc : checkTwoTailBandBlock B fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes c5 fuel count value a2 a0 hc


end OddWeirdSubproblems

/-! Group two-tail certificates under a finite odd head interval. -/

namespace OddWeirdSubproblems

/-- A prime head can close by ranked size, exponent cap, or a two-tail certificate.
A composite head need not carry a certificate. -/
def threeTailHeadOk (B : ℕ) (ss : List Slot) (p : ℕ) (hint : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let b : Box := ⟨ss ++ [⟨p, 1, false⟩], p + 2, 2⟩
  !mayBeOddPrime p ||
    decide (B ≤ number b.minimum * (tailPrimeFloor b.next 2).prod) ||
    decide (2 * number (ss.map Slot.minimum) * p ≤ divisorSum (ss.map Slot.minimum) * (1 + p)) ||
    exponentCapOk B b ||
    twoTailBandOk B b hint.1 hint.2.1 hint.2.2.1 hint.2.2.2

private theorem threeTailHeadOk_closes {B p : ℕ} {ss : List Slot} {hint : ℕ × ℕ × ℕ × ℕ}
    (hp : p.Prime) (ho : Odd p)
    (h : threeTailHeadOk B ss p hint = true) :
    (⟨ss ++ [⟨p, 1, false⟩], p + 2, 2⟩ : Box).ClosedBelow B := by
  have bt : 1 < p + 2 := by omega
  have ep : Odd (p + 2) := by
    obtain ⟨i, hi⟩ := ho
    exact ⟨i + 1, by omega⟩
  simp only [threeTailHeadOk, mayBeOddPrime_of_prime hp, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((a7 | g0) | n3) | r5
  · exact closeBelow_of_ranked_minimum_ge ep a7
  · exact closedBelow_of_closed (close_nondeficient_squarefree_prefix (by decide) g0) B
  · exact exponentCapOk_closes bt ep n3
  · exact twoTailBandOk_closes bt ep r5

/-- The certificate covers all odd heads below the end of its list.
At the first excluded head, three odd floors already exceed the size bound. -/
def threeTailHeadsOk (B : ℕ) (b : Box) (i2 : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let start := twoTailStart b
  let stop := start + 2 * i2.length
  decide (b.remaining = 3 ∧ divisorSum b.minimum < 2 * number b.minimum ∧
    B ≤ number b.minimum * tailMinimum stop 3) &&
  i2.zipIdx.all (λ ⟨hint, i⟩ ↦ threeTailHeadOk B b.slots (start + 2 * i) hint)

theorem threeTailHeadsOk_closes {B : ℕ} {b : Box} {i2 : List (ℕ × ℕ × ℕ × ℕ)}
    (a0 : Odd b.next) (a6 : threeTailHeadsOk B b i2 = true) : b.ClosedBelow B := by
  simp only [threeTailHeadsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at a6
  obtain ⟨⟨hr, c0, a7⟩, hheads⟩ := a6
  rcases b with ⟨ss, next, r⟩
  change r = 3 at hr
  subst r
  let b : Box := ⟨ss, next, 3⟩
  let start := twoTailStart b
  have b7 : Odd (max next (nextThreshold b)) := by
    rcases le_total next (nextThreshold b) with h | h
    · simpa only [ZD h] using nextThreshold_odd b
    · simpa only [ZJ h] using a0
  have u3 : Odd start := firstAllowedOdd_odd b7 32
  apply closeBelow_jump_next (stop := start)
  swap
  · intro p a2 f7 hp ab
    have b0 : p < nextThreshold b := by
      by_contra! h
      exact f7.not_ge (firstAllowedOdd_le_prime b7 ab hp (max_le a2 h) 32)
    have c2 := threshold_odd_product_le ab b0 c0
    have e6 := congrArg (· * p) (Qd c0.le)
    apply closedBelow_of_closed
    apply close_nondeficient_squarefree_prefix (by decide)
    let u := number (ss.map Slot.minimum)
    let s := divisorSum (ss.map Slot.minimum)
    change (2 * u - s) * p ≤ s at c2
    change ((2 * u - s) + s) * p = (2 * u) * p at e6
    change 2 * u * p ≤ s * (1 + p)
    rw [Nat.add_mul] at e6
    rw [Nat.mul_add, Nat.mul_one]
    omega
  apply closeBelow_jump_next (stop := start + 2 * i2.length)
  · exact closeBelow_of_minimum_ge a7
  · intro p a2 f7 hp ab
    let i := (p - start) / 2
    have hi : start + 2 * i = p := by
      obtain ⟨a, ha⟩ := u3
      obtain ⟨c, hc⟩ := ab
      change start = 2 * a + 1 at ha
      dsimp [i]
      omega
    have nq : i < i2.length := by omega
    have d0 : (i2[i], i) ∈ i2.zipIdx := by
      apply List.mem_iff_getElem.mpr
      refine ⟨i, by simpa using nq, ?_⟩
      simp [List.getElem_zipIdx]
    have g8 := hheads _ d0
    change threeTailHeadOk B ss (start + 2 * i) i2[i] = true at g8
    rw [hi] at g8
    exact threeTailHeadOk_closes hp ab g8


end OddWeirdSubproblems

/-! Read a compact sequence of head certificates for the grouped rule. -/

namespace OddWeirdSubproblems

private def readThreeTailHints : ℕ → List ℕ → Option ((List (ℕ × ℕ × ℕ × ℕ)) × List ℕ)
  | 0, rest => some ([], rest)
  | count + 1, source => do
    let (H, rest) ← readVarNat 64 source
    let (hint, rest) ←
      if H = 0 then some ((0, 0, 0, 0), rest)
      else do
        let (Q, rest) ← readVarNat 64 rest
        let (G, rest) ← readVarNat 64 rest
        let (k, rest) ← readVarNat 64 rest
        some ((H, Q, G, k), rest)
    let (i2, rest) ← readThreeTailHints count rest
    some (hint :: i2, rest)

private def readThreeTailHeadPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  | 131 :: 0 :: rest => do
    let (count, rest) ← readVarNat 64 rest
    let (i2, rest) ← readThreeTailHints count rest
    if Odd b.next ∧ threeTailHeadsOk B b i2 = true then some (true, rest) else none
  | _ => (twoTailPruning B).verify b data

def threeTailHeadPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readThreeTailHeadPruning B
  sound := by
    intro b data tail h
    unfold readThreeTailHeadPruning at h
    split at h
    · obtain ⟨⟨count, rest⟩, _, h⟩ := Qa.mp h
      obtain ⟨⟨i2, remaining⟩, _, h⟩ := Qa.mp h
      dsimp only at h
      split at h
      · rename_i a6
        exact threeTailHeadsOk_closes a6.1 a6.2
      · contradiction
    · exact (twoTailPruning B).sound h

def checkThreeTailHeadBlock (B : ℕ) : ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockWithPruning fangOddSplit true B (threeTailHeadPruning B)

theorem checkThreeTailHeadBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (c5 : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (a2 : 1 < b.next) (a0 : Odd b.next)
    (hc : checkThreeTailHeadBlock B fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes c5 fuel count value a2 a0 hc


end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def maxIncrement (s : Slot) (room : ℕ) : ℕ :=
  if s.fixed then 0 else Nat.log s.prime room

/-- Check the independent cap first. If it fails, enumerate the exponent of
the next slot and charge its extra power against the remaining budget. -/
private def sharedExponentBudgetAux (done : Coordinates) (room : ℕ) : List Slot → Bool
  | [] => capNonabundant done
  | s :: ss =>
    capNonabundant (done ++ (s :: ss).map (exponentCapSlot room)) ||
      (List.range (maxIncrement s room + 1)).all λ e ↦
        sharedExponentBudgetAux (done ++ [(s.prime, s.exponent + e)])
          (room / s.prime ^ e) ss

/-- Every exponent vector below the size cutoff is covered by the enumeration. -/
def sharedExponentBudgetOk (B : ℕ) (b : Box) : Bool :=
  sharedExponentBudgetAux [] (exponentBudget B b) (exponentCapSlots b)

private theorem indexProduct_append (as bs : Coordinates) :
    indexProduct (as ++ bs) = indexProduct as * indexProduct bs := by
  simp [indexProduct, List.prod_append]

private theorem indexProduct_le_two {cs : Coordinates} (h : capNonabundant cs = true) :
    indexProduct cs ≤ 2 := by
  have a5 : (divisorSum cs : ℚ) ≤ 2 * number cs := by
    exact_mod_cast (Q4 h : divisorSum cs ≤ 2 * number cs)
  unfold indexProduct
  rw [coordinate_index_eq]
  refine (QZ a5 (by positivity)).trans ?_
  by_cases hz : (number cs : ℚ) = 0 <;> simp [hz]

private theorem sharedExponentBudgetAux_sound {ss : List Slot} {xs : Coordinates}
    (hf : List.Forall₂ NumericalFit ss xs) {done : Coordinates} {room : ℕ}
    (hc : exponentCost ss xs ≤ room)
    (a6 : sharedExponentBudgetAux done room ss = true) :
    indexProduct (done ++ xs) ≤ 2 := by
  induction hf generalizing done room with
  | nil => exact indexProduct_le_two (by simpa [sharedExponentBudgetAux] using a6)
  | @cons s x ss xs hx hf ih =>
    rw [sharedExponentBudgetAux, Bool.or_eq_true] at a6
    rcases a6 with n3 | i3
    · rw [indexProduct_append]
      refine (Qi (indexProduct_cap (.cons hx hf) hc)
        (coordinate_prod_nonneg done)).trans ?_
      change indexProduct done * indexProduct ((s :: ss).map (exponentCapSlot room)) ≤ 2
      rw [← indexProduct_append]
      exact indexProduct_le_two n3
    · let e := x.2 - s.exponent
      have hp : 0 < s.prime := Q7.trans hx.1
      have f1 : 0 < s.prime ^ e := Q1 hp _
      have ar := (cost_pos_and_bound hf).2.1
      change s.prime ^ e * exponentCost ss xs ≤ room at hc
      have s3 : exponentCost ss xs ≤ room / s.prime ^ e :=
        (QG f1).2 (by rw [Nat.mul_comm]; exact hc)
      have he : e ≤ maxIncrement s room := by
        cases h9 : s.fixed
        · simpa [maxIncrement, h9] using
            Zr hx.1 ((Qo _ ar).trans hc)
        · simp [maxIncrement, h9, e, hx.2.2.2 h9]
      have de := Z0.mp i3 e
        (Za.mpr (ZQ he))
      let y := (s.prime, s.exponent + e)
      have g8 : index x.1 x.2 ≤ index y.1 y.2 :=
        index_le_of_numericalFit hx (QN hx.2.2.1).ge
      have c2 : indexProduct (done ++ y :: xs) ≤ 2 := by
        simpa only [List.append_assoc, QO] using ih s3 de
      have t3 : indexProduct (done ++ x :: xs) ≤ indexProduct (done ++ y :: xs) := by
        rw [indexProduct_append, indexProduct_append]
        apply Qi _ (coordinate_prod_nonneg done)
        exact Qz g8 (coordinate_prod_nonneg xs)
      exact t3.trans c2

theorem sharedExponentBudgetOk_closes {b : Box} {B : ℕ} (b9 : 1 < b.next)
    (a0 : Odd b.next) (a6 : sharedExponentBudgetOk B b = true) : b.ClosedBelow B := by
  intro xs ys a1 d3 a7 hw _
  have hf := numericalFit_of_matches b9 a0 a1
  have z1 : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ exponentBudget B b := by
    obtain ⟨k0, _, c2⟩ := cost_pos_and_bound hf
    unfold exponentBudget
    rw [← exponentCapSlots_minimum_eq]
    apply (QG k0).2
    rw [Nat.mul_comm]
    exact c2.trans (by omega)
  have h := sharedExponentBudgetAux_sound hf z1 a6
  change indexProduct (xs ++ ys) ≤ 2 at h
  unfold indexProduct at h
  rw [coordinate_index_eq, divisorSum_eq d3, ← Nat.abundancyIndex] at h
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge h


end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readSharedExponentPruning {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 132 :: 0 :: tail =>
    if 1 < b.next ∧ Odd b.next ∧ sharedExponentBudgetOk B b = true then
      some (true, tail)
    else none
  | _ => fallback.verify b data

def sharedExponentPruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readSharedExponentPruning fallback
  sound := by
    intro b data tail h
    unfold readSharedExponentPruning at h
    split at h
    · split at h
      · rename_i a6
        exact sharedExponentBudgetOk_closes a6.1 a6.2.1 a6.2.2
      · contradiction
    · exact fallback.sound h

theorem checkSharedExponentBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (fallback : BoundedBranchPruning B) (c5 : ClosedBelowCuts B cuts)
    (fuel count value : ℕ) (a2 : 1 < b.next) (a0 : Odd b.next)
    (hc : checkBoundedBlockWithPruning fangOddSplit true B (sharedExponentPruning fallback)
      fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes c5 fuel count value a2 a0 hc


end OddWeirdSubproblems

open scoped BigOperators

namespace OddWeirdSubproblems

/-- A product bound by `z ^ qs.length` persists after adding one to each factor,
in the sense that the shifted product grows by at least the corresponding ratio
of powers. The inequality also holds if some factor is zero. -/
theorem fang_multiplicative_mean {qs : List ℕ} {z : ℕ}
    (j2 : qs.prod ≤ z ^ qs.length) :
    (z + 1) ^ qs.length * qs.prod ≤ z ^ qs.length * (qs.map (· + 1)).prod := by
  by_cases hn : qs.length = 0
  · simp [Q6.mp hn]
  let q (i : Fin qs.length) : ℝ := qs[i.val]
  let P : ℝ := ∏ i : Fin qs.length, q i
  let D : ℝ := ∏ i : Fin qs.length, (q i + 1)
  let w : ℝ := (qs.length : ℝ)⁻¹
  let p : ℝ := P ^ w
  let d : ℝ := D ^ w
  have hq (i : Fin qs.length) : 0 ≤ q i := QT _
  have w7 (i : Fin qs.length) : 0 < q i + 1 :=
    add_pos_of_nonneg_of_pos (hq i) zero_lt_one
  have ci : 0 ≤ P := Finset.prod_nonneg λ i _ ↦ hq i
  have cl : 0 < D := Finset.prod_pos λ i _ ↦ w7 i
  have od : 0 < d := Real.rpow_pos_of_pos cl w
  have ji : 0 ≤ w := inv_nonneg.mpr (QT _)
  have hw : (∑ _i : Fin qs.length, w) = 1 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w]
      using mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn : (qs.length : ℝ) ≠ 0)
  have mean_le (f : Fin qs.length → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∏ i, f i) ^ w ≤ ∑ i, w * f i := by
    rw [← Real.finsetProd_rpow Finset.univ f (λ i _ ↦ hf i)]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ (λ _ ↦ w) f
      (λ _ _ ↦ ji) hw (λ i _ ↦ hf i)
  have d6 := mean_le (λ i ↦ q i / (q i + 1))
    (λ i ↦ Z9 (hq i) (w7 i).le)
  have p1 := mean_le (λ i ↦ 1 / (q i + 1))
    (λ i ↦ Z9 ZI (w7 i).le)
  rw [Zi, Real.div_rpow ci cl.le] at d6
  rw [Zi, Finset.prod_const_one, Real.div_rpow ZI cl.le,
    Real.one_rpow] at p1
  have a5   :
      (∑ i : Fin qs.length, w * (q i / (q i + 1))) +
        (∑ i : Fin qs.length, w * (1 / (q i + 1))) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin qs.length, w := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_add, ← add_div, div_self (w7 i).ne', mul_one]
      _ = 1 := hw
  have ic : p + 1 ≤ d := by
    rw [← one_mul d, ← div_le_iff₀ od, add_div]
    exact (add_le_add d6 p1).trans_eq a5
  have hP : P = (qs.prod : ℝ) := by
    change (∏ i : Fin qs.length, (qs[i.val] : ℝ)) = _
    rw [← Nat.cast_prod (λ i : Fin qs.length ↦ qs[i.val]) Finset.univ,
      Fin.prod_univ_getElem]
  have hD : D = ((qs.map Nat.succ).prod : ℝ) := by
    let shifted (i : Fin qs.length) : ℕ := qs[i.val].succ
    have au : (∏ i, shifted i) = (qs.map Nat.succ).prod :=
      Fin.prod_univ_fun_getElem qs Nat.succ
    calc
      D = ∏ i, (shifted i : ℝ) := by simp only [D, shifted, q, Nat.cast_succ]
      _ = ((∏ i, shifted i) : ℕ) := (Nat.cast_prod shifted Finset.univ).symm
      _ = ((qs.map Nat.succ).prod : ℝ) := congrArg (λ x : ℕ ↦ (x : ℝ)) au
  have di : 0 ≤ (z : ℝ) := QT _
  have oq : P ≤ (z : ℝ) ^ qs.length := by
    rw [hP]
    exact_mod_cast j2
  have my : p ≤ (z : ℝ) := by
    calc
      p ≤ ((z : ℝ) ^ qs.length) ^ w := Real.rpow_le_rpow ci oq ji
      _ = (z : ℝ) := Real.pow_rpow_inv_natCast di hn
  have cz : ((z : ℝ) + 1) * p ≤ (z : ℝ) * d := by
    calc
      ((z : ℝ) + 1) * p = (z : ℝ) * p + p := by rw [add_mul, one_mul]
      _ ≤ (z : ℝ) * p + z := add_le_add_right my _
      _ = (z : ℝ) * (p + 1) := by rw [mul_add, mul_one]
      _ ≤ (z : ℝ) * d := Qi ic di
  have p4 := pow_le_pow_left₀
    (Qy (add_nonneg di ZI) (Real.rpow_nonneg ci w)) cz qs.length
  change (((z : ℝ) + 1) * (P ^ (qs.length : ℝ)⁻¹)) ^ qs.length ≤
    ((z : ℝ) * (D ^ (qs.length : ℝ)⁻¹)) ^ qs.length at p4
  rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow ci hn,
    Real.rpow_inv_natCast_pow cl.le hn, hP, hD] at p4
  exact_mod_cast p4

end OddWeirdSubproblems

/-! Give a certified lower divisor-sum bound for a product with fresh primes. -/

namespace OddWeirdSubproblems

private def exponentOneCoordinates (qs : List ℕ) : Coordinates :=
  qs.map λ q ↦ (q, 1)

private theorem number_exponentOneCoordinates (qs : List ℕ) :
    number (exponentOneCoordinates qs) = qs.prod := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [show exponentOneCoordinates (q :: qs) = (q, 1) :: exponentOneCoordinates qs from rfl]
    rw [number_cons, pow_one, ih, List.prod_cons]

private theorem divisorSum_exponentOneCoordinates (qs : List ℕ) :
    divisorSum (exponentOneCoordinates qs) = (qs.map (· + 1)).prod := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change powerSum q 1 * divisorSum (exponentOneCoordinates qs) = _
    rw [ih, List.map_cons, List.prod_cons]
    have hs : powerSum q 1 = q + 1 := by simp [powerSum, QA]
    rw [hs]

/-- If the geometric mean bound forces the cofactor with the fresh primes to
be nondeficient, this number cannot occur as a proper divisor of a primitive
abundant input. The numerical premises use integer cross-products. -/
theorem not_deficient_of_tail_mean {fs : Coordinates} {qs : List ℕ} {z : ℕ}
    (hv : PrimeCoordinates (fs ++ qs.map λ q ↦ (q, 1))) (hz : 0 < z)
    (j2 : qs.prod ≤ z ^ qs.length)
    (eu : 2 * number fs * z ^ qs.length ≤ divisorSum fs * (z + 1) ^ qs.length) :
    ¬ (number (fs ++ qs.map λ q ↦ (q, 1))).Deficient := by
  have hi := (Qc qs.prod eu).trans
    (by simpa only [Nat.mul_assoc] using
      Qb (divisorSum fs) (fang_multiplicative_mean j2))
  have a5   : 2 * (number fs * qs.prod) ≤ divisorSum fs * (qs.map (· + 1)).prod := by
    have hc : 2 * (number fs * qs.prod) * z ^ qs.length ≤
        divisorSum fs * (qs.map (· + 1)).prod * z ^ qs.length := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hi
    exact le_of_mul_le_mul_right hc (Q1 hz _)
  rw [deficient_iff_divisorSum_lt hv, not_lt, number_append, divisorSum_append]
  change 2 * (number fs * number (exponentOneCoordinates qs)) ≤
    divisorSum fs * divisorSum (exponentOneCoordinates qs)
  simpa only [number_exponentOneCoordinates, divisorSum_exponentOneCoordinates] using a5


private theorem primeCoordinates_of_primes_eq {xs ys : Coordinates}
    (b3 : xs.map Prod.fst = ys.map Prod.fst) (hv : PrimeCoordinates ys) :
    PrimeCoordinates xs := by
  have a9 (cs : Coordinates) :
      (∀ x ∈ cs, Nat.Prime x.1) ↔ ∀ p ∈ cs.map Prod.fst, Nat.Prime p := by simp
  have k9 (cs : Coordinates) :
      cs.Pairwise (λ x y ↦ x.1 < y.1) ↔ (cs.map Prod.fst).Pairwise (· < ·) :=
    Zx.symm
  exact ⟨(a9 xs).mpr (b3.symm ▸ (a9 ys).mp hv.1),
    (k9 xs).mpr (b3.symm ▸ (k9 ys).mp hv.2)⟩

private theorem number_exponentOne_dvd {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    number (exponentOneCoordinates (ys.map Prod.fst)) ∣ number ys := by
  induction ys generalizing p with
  | nil => simp [exponentOneCoordinates]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, _, he, ht⟩ := h
    change q ^ 1 * number (exponentOneCoordinates (ys.map Prod.fst)) ∣
      q ^ e * number ys
    exact Q9 (Zq _ he) (ih ht)

def oldDecrementTailMeanOk (B : ℕ) (b : Box) (i z : ℕ) : Bool :=
  let m := number b.minimum
  let ds := decrement b.minimum i
  let k := b.remaining
  decide (0 < z ∧ number ds < m ∧ B ≤ m * (z ^ k + 1) ∧
    2 * number ds * z ^ k ≤ divisorSum ds * (z + 1) ^ k)

/-- Deleting one old prime power factor and retaining the fresh prime bases
gives a proper divisor whose divisor sum is bounded below by the mean test. -/
theorem oldDecrementTailMeanOk_closes {B : ℕ} {b : Box} {i z : ℕ}
    (a6 : oldDecrementTailMeanOk B b i z = true) : b.ClosedBelow B := by
  intro xs ys a1 hv a7 hw b2
  unfold oldDecrementTailMeanOk at a6
  obtain ⟨hz, ba, hB, a5⟩ := Q4 a6
  let qs := ys.map Prod.fst
  let ds := decrement b.minimum i
  let ys' := exponentOneCoordinates qs
  have fy : ys'.map Prod.fst = ys.map Prod.fst := by
    simp [ys', qs, exponentOneCoordinates, List.map_map, Function.comp_def]
  have cw      : b.minimum.map Prod.fst = xs.map Prod.fst := by
    have matchesPrimes {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
        (ss.map Slot.minimum).map Prod.fst = xs.map Prod.fst := by
      induction h with
      | nil => rfl
      | cons h _ ih => simp only [List.map_cons, Slot.minimum, h.2.1, ih]
    exact matchesPrimes a1.1
  have m3 : PrimeCoordinates (ds ++ ys') := by
    refine primeCoordinates_of_primes_eq ?_ hv
    simp only [List.map_append, ds, decrement_primes, cw, fy]
  have i0 : number b.minimum ∣ number xs := minimum_dvd a1.1
  have p7 : number ys' ∣ number ys := number_exponentOne_dvd a1.2.1
  have bi := Qk (number_pos (primeCoordinates_left hv).1) i0
  have dj : 0 < number ys := number_pos (λ p hp ↦ hv.1 p (Qn _ hp))
  have bg := Qk dj p7
  have cm : 0 < number ys' :=
    number_pos (λ p hp ↦ m3.1 p (Qn _ hp))
  have c2 : qs.prod ≤ z ^ qs.length := by
    rw [← number_exponentOneCoordinates qs]
    change number ys' ≤ z ^ qs.length
    have hq : qs.length = b.remaining := by simpa [qs] using a1.2.2
    rw [hq]
    by_contra! j8
    apply a7.not_ge
    rw [number_append]
    exact hB.trans (Qj bi ((Zw j8).trans bg))
  have c8 : number (ds ++ ys') ∣ number (xs ++ ys) := by
    rw [number_append, number_append]
    exact Q9 ((decrement_dvd _ _).trans i0) p7
  have b0 : number (ds ++ ys') < number (xs ++ ys) := by
    rw [number_append, number_append]
    exact (Qx ba cm).trans_le (Qj bi bg)
  have c3 := not_deficient_of_tail_mean m3 hz c2 (by
    simpa only [qs, List.length_map, a1.2.2] using a5)
  exact c3 (b2 _ (Nat.mem_properDivisors.mpr ⟨c8, b0⟩))


end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readTailMeanPruning {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 133 :: 0 :: tail => do
    let (i, tail) ← readVarNat 64 tail
    let (z, tail) ← readVarNat 64 tail
    if oldDecrementTailMeanOk B b i z then some (true, tail) else none
  | _ => fallback.verify b data

def tailMeanPruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readTailMeanPruning fallback
  sound := by
    intro b data tail h
    unfold readTailMeanPruning at h
    split at h
    · obtain ⟨⟨i, rest⟩, _, h⟩ := Qa.mp h
      obtain ⟨⟨z, rest⟩, _, h⟩ := Qa.mp h
      dsimp only at h
      split at h
      · exact oldDecrementTailMeanOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

theorem checkTailMeanBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (fallback : BoundedBranchPruning B) (c5 : ClosedBelowCuts B cuts)
    (fuel count value : ℕ) (a2 : 1 < b.next) (a0 : Odd b.next)
    (hc : checkBoundedBlockWithPruning fangOddSplit true B
      (tailMeanPruning (sharedExponentPruning fallback)) fuel b cuts count value = true) :
    b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes c5 fuel count value a2 a0 hc


end OddWeirdSubproblems

/-! Use the primitivity condition after dropping the largest fresh prime. -/

namespace OddWeirdSubproblems

private theorem prod_le_power {ps : List ℕ} {z : ℕ} (h : ∀ p ∈ ps, p ≤ z) :
    ps.prod ≤ z ^ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      rw [List.prod_cons, List.length_cons, pow_succ']
      exact Qj (h p (by simp)) (ih λ q hq ↦ h q (by simp [hq]))

private theorem tailExponentPositive {ys : Coordinates} {p : ℕ} (ht : TailFits p ys) :
    ∀ y ∈ ys, 0 < y.2 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
      obtain ⟨q, e⟩ := y
      obtain ⟨_, _, _, _, he, ht⟩ := ht
      intro x hx
      rcases Q2.mp hx with rfl | hx
      · exact he
      · exact ih ht x hx

/-- The product of the remaining bases after deleting the largest prime is
bounded by the same geometric-mean ceiling with one fewer factor. -/
theorem dropLastTailMean_closes {B z : ℕ} {b : Box}
    (hr : 0 < b.remaining) (hz : 0 < z)
    (hB : B ≤ number b.minimum * (z ^ b.remaining + 1))
    (a5   : 2 * number b.minimum * z ^ (b.remaining - 1) ≤
      divisorSum b.minimum * (z + 1) ^ (b.remaining - 1)) :
    b.ClosedBelow B := by
  intro xs ys a1 hv a7 _ b2
  have t1 : ys ≠ [] := by
    intro h
    rw [h] at a1
    have := a1.2.2
    simp at this
    omega
  let zs := ys.dropLast
  let last := ys.getLast t1
  have i3 : zs ++ [last] = ys := List.dropLast_concat_getLast t1
  have m4 : last ∈ ys := by
    rw [← i3]
    simp
  have hp : last.1.Prime := hv.1 last (Qn _ m4)
  have he := tailExponentPositive a1.2.1 last m4
  have b4 {y : ℕ × ℕ} (hy : y ∈ zs) : y ∈ ys := List.dropLast_subset _ hy
  have dq : PrimeCoordinates (xs ++ zs) := by
    apply primeCoordinates_left (ys := [last])
    rw [List.append_assoc, i3]
    exact hv
  let ps := zs.map Prod.fst
  let slots := zs.map λ y ↦ (⟨y.1, 1, false⟩ : Slot)
  have o6 : List.Forall₂ Slot.Fits slots zs := by
    change List.Forall₂ Slot.Fits (zs.map λ y ↦ ⟨y.1, 1, false⟩) zs
    rw [List.forall₂_map_left_iff, List.forall₂_same]
    intro y hy
    exact ⟨dq.1 y (Qn xs hy), rfl,
      tailExponentPositive a1.2.1 y (b4 hy), by simp⟩
  have r4 : slots.map Slot.minimum = ps.map (λ q ↦ (q, 1)) := by
    simp [slots, ps, Slot.minimum, List.map_map, Function.comp_def]
  have p3 : number (slots.map Slot.minimum) = ps.prod := by
    rw [r4]
    simp [number, List.map_map, Function.comp_def]
  have b8 : PrimeCoordinates (b.minimum ++ ps.map (λ q ↦ (q, 1))) := by
    rw [← r4]
    simpa only [Box.minimum, List.map_append] using minimum_valid (Zn a1.1 o6) dq
  have m7 := minimum_dvd a1.1
  have w1 : ps.prod ∣ number zs := p3 ▸ minimum_dvd o6
  have z4 : 0 < number xs := number_pos (primeCoordinates_left hv).1
  have z2 : 0 < number zs :=
    number_pos λ y hy ↦ dq.1 y (Qn xs hy)
  have ae := Qk z4 m7
  have x3 := Qk z2 w1
  have el : last.1 ≤ last.1 ^ last.2 := by
    simpa using Ql hp.pos he
  have ah : ps.prod * last.1 ≤ number ys := by
    rw [← i3, number_append]
    exact Qj x3 (by simpa [number] using el)
  have q5 : ps.prod * last.1 ≤ z ^ b.remaining := by
    by_contra! j8
    apply a7.not_ge
    rw [number_append]
    exact hB.trans (Qj ae ((Zw j8).trans ah))
  have c1 : ps.length = b.remaining - 1 := by
    simp [ps, zs, a1.2.2]
  have w3 : ps.prod ≤ z ^ ps.length := by
    by_contra! j8
    have dh : z < last.1 := by
      by_contra! nk
      apply j8.not_ge
      apply prod_le_power
      intro p hp
      obtain ⟨y, hy, rfl⟩ := Q0.mp hp
      have b9 := (Qr.mp hv.2).2.1.rel_dropLast_getLast hy
      exact b9.le.trans nk
    have f1 : z ^ b.remaining = z ^ ps.length * z := by
      have mr : b.remaining = ps.length + 1 := by omega
      rw [mr, pow_succ]
    rw [f1] at q5
    exact q5.not_gt ((Qx j8 hz).trans_le
      (Qb _ dh.le))
  have c3 := not_deficient_of_tail_mean b8 hz w3 (by simpa only [c1] using a5)
  have c8 : number (b.minimum ++ ps.map (λ q ↦ (q, 1))) ∣ number (xs ++ ys) := by
    rw [← r4, number_append, p3, number_append, ← i3, number_append]
    exact Q9 m7 (Qp w1 _)
  have cp : number zs < number ys := by
    rw [← i3, number_append]
    have gv : 1 < number [last] := hp.one_lt.trans_le (by simpa [number] using el)
    simpa using Qf gv z2
  have b0 : number (b.minimum ++ ps.map (λ q ↦ (q, 1))) < number (xs ++ ys) := by
    rw [← r4, number_append, p3, number_append]
    exact (Qj ae x3).trans_lt
      (Qf cp z4)
  exact c3 (b2 _ (Nat.mem_properDivisors.mpr ⟨c8, b0⟩))

def dropLastTailMeanOk (B : ℕ) (b : Box) (z : ℕ) : Bool :=
  decide (0 < b.remaining ∧ 0 < z ∧ B ≤ number b.minimum * (z ^ b.remaining + 1) ∧
    2 * number b.minimum * z ^ (b.remaining - 1) ≤
      divisorSum b.minimum * (z + 1) ^ (b.remaining - 1))

theorem dropLastTailMeanOk_closes {B z : ℕ} {b : Box}
    (a6 : dropLastTailMeanOk B b z = true) : b.ClosedBelow B := by
  obtain ⟨hr, hz, hB, a5⟩ := Q4 a6
  exact dropLastTailMean_closes hr hz hB a5


end OddWeirdSubproblems

/-! Interpret bounded replay opcode 134 as the drop-largest-tail mean rule. -/

namespace OddWeirdSubproblems

private def readDropLastTailMean {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 134 :: 0 :: tail => do
    let (z, tail) ← readVarNat 64 tail
    if dropLastTailMeanOk B b z then some (true, tail) else none
  | _ => fallback.verify b data

def dropLastTailMeanPruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readDropLastTailMean fallback
  sound := by
    intro b data tail h
    unfold readDropLastTailMean at h
    split at h
    · obtain ⟨⟨z, rest⟩, _, h⟩ := Qa.mp h
      dsimp only at h
      split at h
      · exact dropLastTailMeanOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

theorem checkDropLastTailMeanBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (fallback : BoundedBranchPruning B) (c5 : ClosedBelowCuts B cuts)
    (fuel count value : ℕ) (a2 : 1 < b.next) (a0 : Odd b.next)
    (hc : checkBoundedBlockWithPruning fangOddSplit true B
      (dropLastTailMeanPruning (tailMeanPruning (sharedExponentPruning fallback)))
      fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes c5 fuel count value a2 a0 hc


end OddWeirdSubproblems



/-! Propagate a divisor interval using the size bound on each fresh prime. -/

namespace OddWeirdSubproblems

open Finset

/-- The next prime is at most the supplied ceiling, since its suffix
contains as many prime factors at least that large as there are floors. -/
def freshSizeLiftOk (B C G : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, [], [] => true
  | base, total, lo :: floors, hi :: ceilings =>
    decide (B ≤ base * (hi + 1) ^ (floors.length + 1) ∧ hi * G + 2 * C ≤ total + 1) &&
      freshSizeLiftOk B C G (base * lo) (total * lo) floors ceilings
  | _, _, _, _ => false

private theorem suffixPower_le_number {ys : Coordinates} {p : ℕ}
    (ht : TailFits p ys) : p ^ ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨c4, _, hq, _, he, ht⟩ := ht
    rw [List.length_cons, pow_succ', number_cons]
    exact Qj
      (c4.trans (by simpa using Ql hq.pos he))
      (ih (tailFits_weaken (by omega) ht))

/-- A checked table of suffix ceilings verifies the existing interval-lift
inequalities even when the new prime exponents are larger than one. -/
theorem freshSizeLiftOk_sound {B C G base total P : ℕ}
    {pre ys : Coordinates} {floors ceilings : List ℕ}
    (hP : 2 ≤ P) (ht : TailFits P ys) (hf : RankFloor floors ys)
    (c1 : floors.length = ys.length) (hB : number (pre ++ ys) < B)
    (hb : base ≤ number pre) (hs : total ≤ divisorSum pre - number pre)
    (f5 : 2 * C ≤ divisorSum pre - number pre)
    (d6 : number pre ≤ 2 * (divisorSum pre - number pre))
    (a6 : freshSizeLiftOk B C G base total floors ceilings = true) :
    knownTailLiftOk C G pre ys = true := by
  induction ys generalizing pre floors ceilings P base total with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨p, a⟩ := y
    cases floors with
    | nil => simp at c1
    | cons lo floors =>
      cases ceilings with
      | nil => simp [freshSizeLiftOk] at a6
      | cons hi ceilings =>
        obtain ⟨jv, s9, hp, gs, ha, o8⟩ := ht
        obtain ⟨a2, nt⟩ := hf
        simp only [List.length_cons, Nat.succ.injEq] at c1
        simp only [freshSizeLiftOk, Bool.and_eq_true, decide_eq_true_eq] at a6
        obtain ⟨⟨kr, hGhi⟩, hok'⟩ := a6
        have f7  : p ≤ hi := by
          by_contra! h
          have f1 := QU (show hi + 1 ≤ p by omega) (ys.length + 1)
          have hh := Qj hb (f1.trans
            (suffixPower_le_number (p := p) (ys := (p, a) :: ys)
              ⟨le_rfl, s9, hp, gs, ha, o8⟩))
          rw [number_append] at hB
          exact hB.not_ge (kr.trans (by simpa only [c1] using hh))
        let T := divisorSum pre - number pre
        let q := p ^ a
        let next := pre ++ [(p, a)]
        have hq : p ≤ q := by simpa [q] using Ql hp.pos ha
        have w7 : 1 ≤ q := hp.one_lt.le.trans hq
        have hn : number next = number pre * q := by simp [next, q, number]
        have u1 : T * q ≤ divisorSum next - number next := by
          have a5 : divisorSum next = divisorSum pre * powerSum p a := by
            simp [next, divisorSum]
          rw [hn, a5, show T = divisorSum pre - number pre from rfl, Nat.sub_mul]
          have k7 : q ≤ powerSum p a := by
            cases a <;> simp [q, powerSum]
          exact ZM (Qb _ k7) _
        have cf : base * lo ≤ number next := by
          rw [hn]
          exact Qj hb (a2.trans hq)
        have s8 : total * lo ≤ divisorSum next - number next :=
          (Qj hs (a2.trans hq)).trans u1
        have dv : T ≤ divisorSum next - number next := by
          simpa using (Qb T w7).trans u1
        have r8 : number next ≤ 2 * (divisorSum next - number next) := by
          calc
            number next = number pre * q := hn
            _ ≤ 2 * T * q := Qc q d6
            _ ≤ _ := by simpa only [Nat.mul_assoc] using Qb 2 u1
        have dx : p * G + 2 * C ≤ T + 1 :=
          (Qe                   (Qc                   G f7) _).trans
            (hGhi.trans (Qe hs 1))
        have dw : number pre + 2 * C ≤ (p + 1) * T + 1 := by
          have po : 4 * T ≤ (p + 1) * T := Qc T (by omega)
          change 2 * C ≤ T at f5
          change number pre ≤ 2 * T at d6
          omega
        simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨dx, dw⟩, ?_⟩
        apply ih (P := p + 2) (by omega) o8 nt c1
          (by simpa only [next, List.append_assoc, QO] using hB)
          cf s8 (f5.trans dv) r8 hok'

private theorem fixed_core_eq {ss : List Slot} {xs : Coordinates}
    (o6 : List.Forall₂ Slot.Fits ss xs)
    (e7 : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction o6 with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have he : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (e7 s (by simp))).symm
    simp [he, ih (λ t ht ↦ e7 t (Qg _ ht))]

def boundedTailPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  b.slots.all Slot.fixed && data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G && lowModulusOk data.seed data.low (paletteModulus b) &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T (tailPrimeFloor b.next b.remaining) ceilings

theorem boundedTailPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ} {ceilings : List ℕ}
    (a6 : boundedTailPaletteOk B b G k ceilings = true) : b.ClosedBelow B := by
  intro xs ys a1 hv a7 hw _
  have i9 := paletteModulus_dvd_of_matches a1
  simp only [boundedTailPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at a6
  obtain ⟨⟨⟨⟨⟨⟨e7, c6⟩, hliftlow⟩, hlowmod⟩, hP, a0, hG, hC, hCm, k6, f5,
    d6⟩, m0⟩, d4⟩ := a6
  have he := fixed_core_eq a1.1 e7
  change xs = b.minimum at he
  subst xs
  let data := buildCentralCover (b.minimum.take k)
  have n0 := primeCoordinates_left hv
  obtain ⟨a4, b6, g6⟩ :=
    prefixCoverFromData n0 c6 k6 hC hG hliftlow m0
  have hT := properSum_of_validCoordinates n0
  have a3 : knownTailLiftOk data.low G b.minimum ys = true :=
    freshSizeLiftOk_sound hP a1.2.1 (tailPrimeFloor_correct a0 a1.2.1 _)
      (by rw [tailPrimeFloor_length, a1.2.2]) a7 le_rfl le_rfl f5 d6 d4
  have g5 := (lowDensityOk_sound b6 hliftlow).mono g6
  have f8 := knownTailLiftOk_sound hv hC hG (hT.symm ▸ f5) g5 (hT.symm ▸ a4) a3
  have f3 : number b.minimum ∣ number (b.minimum ++ ys) := by
    rw [number_append]
    exact Qh _ _
  have b4 := properDivisors_subset_of_dvd hw.1.pos f3
  apply hw.2
  rw [divisorSum_eq hv] at i9
  apply pseudoperfect_of_central_and_modulus hw.1
    (hCm.trans (Qk hw.1.pos f3)) f8 _ i9.1 i9.2
  intro x hx aj
  obtain ⟨s, bl, a5⟩ := lowModulusOk_sound b6 hlowmod x hx aj
  exact ⟨s, bl.trans (g6.trans b4), a5⟩


end OddWeirdSubproblems


/-! Read bounded-tail interval certificates in the existing replay stream. -/

namespace OddWeirdSubproblems

private def readBoundedTailPalette {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 136 :: 0 :: tail => do
    let (k, tail) ← readVarNat 64 tail
    let (G, tail) ← readVarNat 64 tail
    let (ceilings, tail) ← readNatList b.remaining tail
    if boundedTailPaletteOk B b G k ceilings then some (true, tail) else none
  | _ => fallback.verify b data

def boundedTailPalettePruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readBoundedTailPalette fallback
  sound := by
    intro b data tail h
    unfold readBoundedTailPalette at h
    split at h
    · obtain ⟨⟨k, _⟩, _, h⟩ := Qa.mp h
      obtain ⟨⟨G, _⟩, _, h⟩ := Qa.mp h
      obtain ⟨⟨ceilings, _⟩, _, h⟩ := Qa.mp h
      dsimp only at h
      split at h
      · exact boundedTailPaletteOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

theorem checkBoundedTailPaletteBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (fallback : BoundedBranchPruning B) (c5 : ClosedBelowCuts B cuts)
    (fuel count value : ℕ) (a2 : 1 < b.next) (a0 : Odd b.next)
    (hc : checkBoundedBlockWithPruning fangOddSplit true B
      (boundedTailPalettePruning
        (dropLastTailMeanPruning (tailMeanPruning (sharedExponentPruning fallback))))
      fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes c5 fuel count value a2 a0 hc


end OddWeirdSubproblems


/-! Exclude a small abundance excess by restricting the cofactor to one residue class. -/

namespace OddWeirdSubproblems

/-- If a fixed divisor-sum factor divides both values of the abundance
equation, the two cofactors agree modulo that factor divided by its gcd
with the coefficient. The first member of this class at or above the
cofactor floor gives a lower bound. -/
theorem cofactor_ge_of_excess_residue {A S E L r t : ℕ}
    (hS : 0 < S) (hL : L ≤ t)
    (hr : S ∣ A * r + E) (ht : S ∣ A * t + E) :
    let M := S / Nat.gcd S A
    L + ((r % M + M - L % M) % M) ≤ t := by
  let M := S / Nat.gcd S A
  change L + ((r % M + M - L % M) % M) ≤ t
  have h0 : 0 < M := Nat.div_pos (Qk hS (QR _ _))
    (Nat.gcd_pos_of_pos_left _ hS)
  have he : A * t ≡ A * r [MOD S] :=
    Nat.ModEq.add_right_cancel' E
      ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm)
  have i9 : t ≡ r [MOD M] := he.cancel_left_div_gcd hS
  have pk : L % M < M := Nat.mod_lt _ h0
  have a5 : L % M ≤ r % M + M := by omega
  have jc : t ≡ r % M + M [MOD M] := by
    calc
      t ≡ r [MOD M] := i9
      _ ≡ r % M + 0 [MOD M] := by simpa using (Nat.mod_modEq r M).symm
      _ ≡ r % M + M [MOD M] := Nat.ModEq.rfl.add (Nat.modulus_modEq_zero.symm)
  have b4 : t - L ≡ r % M + M - L % M [MOD M] :=
    jc.sub hL a5 (Nat.mod_modEq L M).symm
  have d7 := (show (r % M + M - L % M) % M = (t - L) % M from b4.symm).trans_le
    (Nat.mod_le _ _)
  omega

/-- The bound rejects a hole when its first available residue exceeds
the cofactor ceiling. -/
theorem cofactor_residue_excludes {A S E L H r t : ℕ} (hS : 0 < S)
    (hL : L ≤ t) (hH : t ≤ H) (hr : S ∣ A * r + E)
    (e8   : let M := S / Nat.gcd S A
      H < L + ((r % M + M - L % M) % M)) :
    ¬ S ∣ A * t + E := by
  intro ht
  exact e8.not_ge ((cofactor_ge_of_excess_residue hS hL hr ht).trans hH)


end OddWeirdSubproblems


/-! Bounded divisor palettes with certified exclusion of missing low excesses. -/

namespace OddWeirdSubproblems

open Finset

private theorem residue_number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact λ q hq hd ↦ (hq.ne_one (Zs.mp hd)).elim
  | @cons s x ss xs hx a3 ih =>
    obtain ⟨hq, he, d7, h9⟩ := hx
    obtain ⟨k, hk, e4, f6⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Qm (Q1 (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, e4]
      rw [← he, ← QN d7, ZP]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have p6 : extra = 0 := by dsimp [extra]; rw [h9 hf]; simp
            rw [p6, pow_zero] at h
            exact (hp.ne_one (Zs.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (QS hs).mp (hp.dvd_of_dvd_pow h) with h | f0
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, f0.symm⟩
      · obtain ⟨t, ht, y7, b3⟩ := f6 p hp h
        exact ⟨t, Qg _ ht, y7, b3⟩

private theorem properSum_ratio_of_dvd {m u T : ℕ}
    (hm : 0 < m) (hu : 0 < u) (f3 : m ∣ u)
    (hT : T = ∑ d ∈ m.properDivisors, d) (d6 : m ≤ 2 * T) :
    u ≤ 2 * ∑ d ∈ u.properDivisors, d := by
  have h := Nat.abundancyIndex_le_of_dvd hu.ne' f3
  rw [Nat.abundancyIndex, Nat.abundancyIndex, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, ← hT, Nat.cast_add, Nat.cast_add,
    div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hu)] at h
  have hr : (m : ℚ) ≤ 2 * T := by exact_mod_cast d6
  have hs : (0 : ℚ) < m := by exact_mod_cast hm
  have ii : (u : ℚ) ≤ 2 * ((∑ d ∈ u.properDivisors, d : ℕ) : ℚ) := by
    by_contra! hh
    nlinarith [Qy (ZO.mpr hr) (show (0 : ℚ) ≤ u by positivity),
      mul_pos (Zc.mpr hh) hs]
  exact_mod_cast ii

private theorem odd_number_of_factors {xs : Coordinates}
    (h : ∀ x ∈ xs, Odd x.1) : Odd (number xs) := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    rw [number_cons]
    exact (h x (by simp)).pow.mul (ih λ y hy ↦ h y (Qg _ hy))

private theorem odd_of_fits {ss : List Slot} {xs : Coordinates}
    (a8 : List.Forall₂ Slot.Fits ss xs) (h : ∀ s ∈ ss, Odd s.prime) :
    ∀ x ∈ xs, Odd x.1 := by
  induction a8 with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    intro y hy
    rcases Q2.mp hy with rfl | hy
    · exact hx.2.1 ▸ h s (by simp)
    · exact ih (λ t ht ↦ h t (Qg _ ht)) y hy

private theorem odd_of_residue_tail {p : ℕ} {ys : Coordinates} (ht : TailFits p ys) :
    ∀ y ∈ ys, Odd y.1 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, ho, _, ht⟩ := ht
    intro y hy
    rcases Q2.mp hy with rfl | hy
    · exact ho
    · exact ih ht y hy

private def cofactorHoles (S M C bits : ℕ) : List ℕ :=
  ((List.range (C / M + 1)).map (M * ·)).filter λ e ↦
    decide (0 < e ∧ e < C ∧ (¬ 4 ∣ S ∨ e % 4 = 2)) && !bits.testBit e

private theorem mem_cofactorHoles {S M C bits e : ℕ} (he : 0 < e) (hC : e < C)
    (hM : M ∣ e) (h4 : ¬ 4 ∣ S ∨ e % 4 = 2) (hb : bits.testBit e = false) :
    e ∈ cofactorHoles S M C bits := by
  simp only [cofactorHoles, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', he, hC, h4, hb, and_true]
  refine Q0.mpr ⟨e / M, Za.mpr (ZQ
    (Nat.div_le_div_right hC.le)), ?_⟩
  exact Nat.mul_div_cancel' hM

private def cofactorResiduesOk (A S L H : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | e :: o5, r :: residues =>
    let M := S / Nat.gcd S A
    decide (S ∣ A * r + e ∧ H < L + ((r % M + M - L % M) % M)) &&
      cofactorResiduesOk A S L H o5 residues
  | _, _ => false

private theorem cofactorResiduesOk_excludes {A S L H t : ℕ} {o5 residues : List ℕ}
    (hS : 0 < S) (hL : L ≤ t) (hH : t ≤ H)
    (a6 : cofactorResiduesOk A S L H o5 residues = true) :
    ∀ e ∈ o5, ¬ S ∣ A * t + e := by
  induction o5 generalizing residues with
  | nil => simp
  | cons pm o5 ih =>
    cases residues with
    | nil => simp [cofactorResiduesOk] at a6
    | cons r residues =>
      simp only [cofactorResiduesOk, Bool.and_eq_true, decide_eq_true_eq] at a6
      intro e he
      rcases Q2.mp he with rfl | he
      · exact cofactor_residue_excludes hS hL hH a6.1.1 a6.1.2
      · exact ih a6.2 e he

private def cofactorFixedSigma (b : Box) : ℕ :=
  ((b.slots.filter Slot.fixed).map λ s ↦ powerSum s.prime s.exponent).prod

/-- The interval hypotheses for the core and every tail position, together
with one certified cofactor residue for each missing low excess. -/
def cofactorPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings residues : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧ 0 < S ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    b.slots.all (λ s ↦ decide (Odd s.prime) && (s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * data.low ≤ divisorSum (b.minimum.erase s.minimum) + 1))) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T floors ceilings &&
    cofactorResiduesOk (2 * m) S floors.prod ((B - 1) / m)
      (cofactorHoles S (Nat.gcd S (2 * m)) data.low (subsetBits data.seed)) residues

private theorem odd_excess_mod_four {n E S : ℕ} (hn : Odd n)
    (hS : S ∣ 2 * n + E) : ¬ 4 ∣ S ∨ E % 4 = 2 := by
  by_cases hs : 4 ∣ S
  · right
    obtain ⟨u, hu⟩ := hn
    obtain ⟨v, hv⟩ := hs.trans hS
    omega
  · exact Or.inl hs

theorem cofactorPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ}
    {ceilings residues : List ℕ}
    (a6 : cofactorPaletteOk B b G k ceilings residues = true) : b.ClosedBelow B := by
  intro xs ys a1 hv a7 hw _
  let m := number b.minimum
  let u := number xs
  let n := number (xs ++ ys)
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  let C := data.low
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  simp only [cofactorPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at a6
  obtain ⟨⟨⟨⟨⟨⟨c6, d5⟩, hP, a0, hG, hC, hCm, hS, hpreT, f5, d6⟩, e3⟩,
    m0⟩, d4⟩, hresidue⟩ := a6
  have i0 := primeCoordinates_left hv
  have n0 := minimum_valid a1.1 i0
  have hm : 0 < m := number_pos n0.1
  have hu : 0 < u := number_pos i0.1
  have hn : 0 < n := hw.1.pos
  have gx : Odd n :=
    odd_number_of_factors λ x hx ↦ (List.mem_append.mp hx).elim
      (odd_of_fits a1.1 (λ s hs ↦ (e3 s hs).1) x)
      (odd_of_residue_tail a1.2.1 x)
  obtain ⟨a4, b6, g6⟩ := prefixCoverFromData n0 c6 hpreT hC hG d5 m0
  have cg : (∑ d ∈ m.properDivisors, d) = T := properSum_of_validCoordinates n0
  have g5 : DenseLowSums m.properDivisors C G := (lowDensityOk_sound b6 d5).mono g6
  obtain ⟨extra, an, ck, f6⟩ := residue_number_of_fits_mul a1.1
  change u = m * extra at ck
  have et : m ∣ u := ⟨extra, ck⟩
  have b4 := properDivisors_subset_of_dvd hu et
  have fo := properSum_of_validCoordinates i0
  have aw : T ≤ divisorSum xs - u := cg ▸ fo ▸ Qq b4
  have r8 : u ≤ 2 * (divisorSum xs - u) :=
    fo ▸ properSum_ratio_of_dvd hm hu et cg.symm d6
  have j9 (q : ℕ) (hp : q.Prime) (hd : q ∣ extra) :
      q ∣ m ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] m).divisors, d) + 1 := by
    obtain ⟨s, hs, h9, f0⟩ := f6 q hp hd
    obtain ⟨he, d2⟩ := (e3 s hs).2.resolve_left (by simp [h9])
    have dz : (q, s.exponent) ∈ b.minimum := by
      exact Q0.mpr ⟨s, hs, by simp [Slot.minimum, f0]⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨f4, hq, e5, e4⟩ := erase_coordinate n0 dz
    have u8 : PrimeCoordinates rest := f4
    have q8 : ¬ q ∣ number rest := e5
    change m = number rest * q ^ s.exponent at e4
    have hc : ordCompl[q] m = number rest := by
      rw [e4, Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq q8]
    constructor
    · rw [e4]
      exact QJ (ZF q he.ne') _
    · rw [hc, ← divisorSum_eq u8]
      simpa only [Slot.minimum, f0] using d2
  have dd : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [ck]
    exact cover_mul_existing_prime_factors hm an hG (cg.symm ▸ f5)
      (cg.symm ▸ a4) g5 j9
  have a3 : knownTailLiftOk C G xs ys = true :=
    freshSizeLiftOk_sound hP a1.2.1 (tailPrimeFloor_correct a0 a1.2.1 _)
      (by rw [tailPrimeFloor_length, a1.2.2]) a7 (Qk hu et) aw
      (f5.trans aw) r8 d4
  have f8 := knownTailLiftOk_sound hv hC hG (fo.symm ▸ f5.trans aw)
    (g5.mono b4) dd a3
  have y8 : n = m * (extra * number ys) := by
    change number (xs ++ ys) = _
    rw [number_append]
    change u * number ys = _
    rw [ck, Nat.mul_assoc]
  have ca : m ∣ n := ⟨_, y8⟩
  have pz : C ≤ n := hCm.trans (Qk hn ca)
  have gj := properDivisors_subset_of_dvd hn ca
  let total := ∑ d ∈ n.properDivisors, d
  let E := total - n
  have ha : n < total := hw.1
  have hE : 0 < E := Q5 ha
  have hσ : divisorSum (xs ++ ys) = 2 * n + E := by
    rw [divisorSum_eq hv, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change total + n = _
    dsimp only [E]
    omega
  have e7 : S ∣ 2 * n + E := by
    rw [← hσ, divisorSum_append]
    exact Qp (fixedPowerSum_prod_dvd a1.1) _
  have hM : Nat.gcd S (2 * m) ∣ E := by
    have h1 := (QR S (2 * m)).trans e7
    have h2 : Nat.gcd S (2 * m) ∣ 2 * n := by
      rw [y8, ← Nat.mul_assoc]
      exact Qp (Zd _ _) _
    simpa using Z2 h1 h2
  have ao        : HasSubsetSum n.properDivisors E := by
    by_cases r6 : E < C
    · by_cases hb : (subsetBits data.seed).testBit E = true
      · obtain ⟨ds, f9, hs⟩ := testBit_subsetBits b6 hb
        exact ⟨ds, f9.trans (g6.trans gj), hs⟩
      · have ik := mem_cofactorHoles hE r6 hM (odd_excess_mod_four gx e7)
          (Bool.eq_false_of_not_eq_true hb)
        let t := extra * number ys
        have hL : floors.prod ≤ t :=
          (tailPrimeFloor_product_le a0 a1.2.1 a1.2.2.ge).trans
            (Qs _ an)
        have hH : t ≤ (B - 1) / m := by
          apply (QG hm).mpr
          change n < B at a7
          have d7 : n ≤ B - 1 := by omega
          rwa [y8, Nat.mul_comm] at d7
        have z8 : S ∣ 2 * m * t + E := by
          rw [Nat.mul_assoc, ← y8]
          exact e7
        exact (cofactorResiduesOk_excludes hS hL hH hresidue E ik z8).elim
    · change Covered n.properDivisors C (total - C) at f8
      exact f8 E (by omega) (by dsimp only [E]; omega)
  obtain ⟨ds, f9, hs⟩ := ao
  apply hw.2
  refine ⟨hn, n.properDivisors \ ds, Finset.sdiff_subset, ?_⟩
  have a5 := QM (f := λ d : ℕ ↦ d) f9
  change _ + _ = total at a5
  dsimp only [E] at hs
  omega


end OddWeirdSubproblems


/-! Decode cofactor-residue palettes with the existing replay as fallback. -/

namespace OddWeirdSubproblems

private def readCofactorPalette {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 137 :: 0 :: tail => do
    let (k, tail) ← readVarNat 64 tail
    let (G, tail) ← readVarNat 64 tail
    let (ceilings, tail) ← readNatList b.remaining tail
    let (residues, tail) ← readLengthPrefixed tail
    if cofactorPaletteOk B b G k ceilings residues then some (true, tail) else none
  | _ => fallback.verify b data

def cofactorPalettePruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readCofactorPalette fallback
  sound := by
    intro b data tail h
    unfold readCofactorPalette at h
    split at h
    · obtain ⟨⟨k, _⟩, _, h⟩ := Qa.mp h
      obtain ⟨⟨G, _⟩, _, h⟩ := Qa.mp h
      obtain ⟨⟨ceilings, _⟩, _, h⟩ := Qa.mp h
      obtain ⟨⟨residues, _⟩, _, h⟩ := Qa.mp h
      dsimp only at h
      split at h
      · exact cofactorPaletteOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

theorem checkCofactorPaletteBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (fallback : BoundedBranchPruning B) (c5 : ClosedBelowCuts B cuts)
    (fuel count value : ℕ) (a2 : 1 < b.next) (a0 : Odd b.next)
    (hc : checkBoundedBlockWithPruning fangOddSplit true B
      (cofactorPalettePruning (boundedTailPalettePruning
        (dropLastTailMeanPruning (tailMeanPruning (sharedExponentPruning fallback)))))
      fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes c5 fuel count value a2 a0 hc


end OddWeirdSubproblems


/-! Apply a bounded certificate to a prime prefix with individually prescribed exponents. -/

namespace OddWeirdSubproblems

theorem pseudoperfect_of_fangSpecifiedPrefix {n next remaining : ℕ} {ss : List Slot}
    (root : Box.ClosedBelow ⟨ss, next, remaining⟩ (10 ^ 21))
    (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (b2 : ∀ d ∈ n.properDivisors, d.Deficient)
    (o6 : ∀ s ∈ ss, Slot.Fits s (s.prime, n.factorization s.prime)) (b9 : 2 < next)
    (i7 : n.primeFactors.card = ss.length + remaining)
    (cq : (ss.map Slot.prime).Pairwise (· < ·))
    (cu : n.primeFactors.filter (· < next) = (ss.map Slot.prime).toFinset) :
    n.Pseudoperfect := by
  let tailPrimes := n.primeFactors.filter (next ≤ ·)
  have memSmall (p : ℕ) : p ∈ ss.map Slot.prime ↔ p ∈ n.primeFactors ∧ p < next := by
    rw [← List.mem_toFinset, ← cu, QI]
  have memLarge (p : ℕ) : p ∈ tailPrimes.sort ↔ p ∈ n.primeFactors ∧ next ≤ p := by
    simp only [tailPrimes, Finset.mem_sort, QI]
  have gk    : n.primeFactors.sort = (ss.map Slot.prime) ++ tailPrimes.sort := by
    apply n.primeFactors.sortedLT_sort.pairwise.eq_of_mem_iff
    · refine Qr.mpr ⟨cq, tailPrimes.sortedLT_sort.pairwise, ?_⟩
      intro p hp q hq
      exact ((memSmall p).mp hp).2.trans_le ((memLarge q).mp hq).2
    · intro p
      rw [Finset.mem_sort, List.mem_append, memSmall, memLarge]
      constructor
      · intro hp
        by_cases b0 : p < next
        · exact Or.inl ⟨hp, b0⟩
        · exact Or.inr ⟨hp, Zz b0⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  let xs : Coordinates := ss.map (λ s ↦ (s.prime, n.factorization s.prime))
  let ys : Coordinates := tailPrimes.sort.map (λ p ↦ (p, n.factorization p))
  have d3 : primeCoordinates n = xs ++ ys := by
    simp only [primeCoordinates, gk, List.map_append, List.map_map, Function.comp_def, xs, ys]
  have b8 : PrimeCoordinates (xs ++ ys) := by
    rw [← d3]
    exact ⟨λ x hx ↦ (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  have e3 : List.Forall₂ Slot.Fits ss xs := by
    change List.Forall₂ Slot.Fits ss (ss.map λ s ↦ (s.prime, n.factorization s.prime))
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact o6
  have a3    : TailFits next ys := by
    apply tailFits_of_sorted b9 _ _ (Qr.mp b8.2).2.1
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Q0.mp hx
      exact ((memLarge p).mp hp).2
    · intro x hx
      have d0 : x ∈ primeCoordinates n := d3.symm ▸ Qn xs hx
      exact ⟨(primeCoordinates_prime_pos d0).1, primeCoordinates_odd ho d0,
        (primeCoordinates_prime_pos d0).2⟩
  have s0 : ys.length = remaining := by
    have c1 := primeCoordinates_length n
    rw [d3, List.length_append, i7] at c1
    have i0 : xs.length = ss.length := by simp [xs]
    omega
  have e4 : number (xs ++ ys) = n := by
    rw [← d3]
    exact primeCoordinates_prod ho.pos.ne'
  by_contra w9
  exact root xs ys ⟨e3, a3, s0⟩ b8 (e4.symm ▸ hn)
    (e4.symm ▸ ⟨ha, w9⟩) (e4.symm ▸ b2)

end OddWeirdSubproblems


namespace OddWeirdSubproblems

theorem primeFactors_filter_eq_of_odd_le17 {n next : ℕ} {ps : List ℕ}
    (ho : Odd n) (b9 : next ≤ 17)
    (d0 : ∀ p ∈ ([3, 5, 7, 11, 13] : List ℕ), p < next → (p ∣ n ↔ p ∈ ps))
    (bp : ∀ p ∈ ps, Nat.Prime p ∧ p < next ∧ p ∈ ([3, 5, 7, 11, 13] : List ℕ)) :
    n.primeFactors.filter (· < next) = ps.toFinset := by
  ext p
  simp only [QI, Nat.mem_primeFactors, ne_eq, List.mem_toFinset]
  constructor
  · rintro ⟨⟨hp, c8, _⟩, b0⟩
    have eo : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr c8)
    have h2 := hp.two_le
    have pe : p < 17 := Z8 b0 b9
    have c9     : p ∈ ([3, 5, 7, 11, 13] : List ℕ) := by
      have : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
        interval_cases p
        all_goals first
          | exact absurd rfl eo
          | exact absurd hp (by decide)
          | omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    exact (d0 p c9 b0).mp c8
  · intro br
    obtain ⟨hp, b0, c9⟩ := bp p br
    exact ⟨⟨hp, (d0 p c9 b0).mpr br, ho.pos.ne'⟩, b0⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def rawFangClosedBelow (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (λ s x ↦
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (λ x rest cutoff ↦
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (λ _ : ℕ ↦ True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (λ x y ↦ x.1 < y.1)) →
    let n := ((xs ++ ys).map λ (p, e) ↦ p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private theorem rawTail_eq (ys : Coordinates) (next : ℕ) :
    ys.foldr (λ x rest cutoff ↦
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (λ _ : ℕ ↦ True) next = TailFits next ys := by
  induction ys generalizing next with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    simp only [List.foldr_cons, TailFits, ih]

theorem box_closedBelow_iff_raw {slots : List (ℕ × ℕ × Bool)} {next remaining bound : ℕ} :
    (⟨slots.map (λ s ↦ ⟨s.1, s.2.1, s.2.2⟩), next, remaining⟩ : Box).ClosedBelow bound ↔
      rawFangClosedBelow slots next remaining bound := by
  simp only [Box.ClosedBelow, Box.Matches, Slot.Fits, PrimeCoordinates, number,
    rawFangClosedBelow, List.forall₂_map_left_iff, rawTail_eq] <;> rfl

end OddWeirdSubproblems

end FangRankSevenSharedFirstOpenCofactor


open FangRankSevenSharedFirstOpenCofactor.OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro kv ku kt ks jf
  have cert258 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,2,true⟩],17,4⟩ : Box).ClosedBelow (10 ^ 21) := box_closedBelow_iff_raw.mpr kv
  have cert526 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨13,1,false⟩],17,4⟩ : Box).ClosedBelow (10 ^ 21) := box_closedBelow_iff_raw.mpr ku
  have cert527 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,1,false⟩],17,4⟩ : Box).ClosedBelow (10 ^ 21) := box_closedBelow_iff_raw.mpr kt
  have cert529 : (⟨[⟨3,3,true⟩,⟨7,1,true⟩,⟨13,1,false⟩],17,4⟩ : Box).ClosedBelow (10 ^ 21) := box_closedBelow_iff_raw.mpr ks
  have cert1794 : (⟨[⟨3,4,false⟩,⟨7,1,false⟩,⟨13,1,false⟩],17,4⟩ : Box).ClosedBelow (10 ^ 21) := box_closedBelow_iff_raw.mpr jf
  have cert220 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨43,1,true⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      18 92 0x1a68dadff0189cca6850202c0ed9f0182b30303008916000612010710011029010e3201670100063401650201030006130102030080030306000303060b000a09010001000506018000000203000000005302010c001b0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have cert221 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert220 (.nil))
      16 488 0x20302d3928bedc89f01ecc9a788c5c51fb7ddbec0910691e7c3f2d4c904c4d5faa8cf9503de8d95c3ccbb08a4b6d2a7dc8b07bdededc2d9b105f0dca3f8d3fd058a93bf93d1a30a18a3039501c54e0006490103a8d9decffd11e4cb90d3c312ef80e68baf1bc2ae91ca8f5fb6d8b2db0f9ba88ab6a112bac98adde505898dae928b0693c383c9f714cfb4b5cdbd0a0893f814e505b543000601940115e0ef9ae31595d4b9b319d6dea5d907879c93910bc8a5ffb70502ded9d20188aa0302008919c6cacac90af9d6e98d1af8d28afb03d39cf8af13d2989a9d050297afc50180b1030200890593bdce9f0e86e3e1df01dbe9efb504d7cbf5f513fea7eedf0501f2dde279d703020089079feabfbd0ef9e4dbb50bd0c08e9b04fdf6f3e701d4d2a6cd0501d5dff977d5030200890192001001bb010203634a00820303030305000303050001a7fafbf7408f9fe9678fabdd01a8b8c6ed01cfb8d2e167ccf6d301dccd9aaf74e1bea1019be1ca9533f5ee870a02ffe60dc3030200890febe1dddead1fe1938093930aa3d285ae8f33d8d8adc0af1e9b97b2dbab2e90c8d590912380a9a4afd532f5dac6e4bb1db899cbffb72dadcaeeb49d0a01b0f48867f0030200890000510191000618014f020103000506018000000203000000004702010c00170101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have cert222 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨37,1,true⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      20 131 0x199dce5dd46aac1e374cbddb73cc9f3c76aeb8f9b17b8eba101a29cbe9d4eea9aa37d8bb5f729d991fd0a07f7c114c0030200890203003700074a01185d0101db0200070e01cf0201000001a5020100000000019f02011100122101061501020306000205000523011110010203008002030080030306000303060f00220101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have cert223 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],53,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      23 215 0x601a30103030600040005019d01e102751a0909018a1240181e0101010c0502120008700103df02010000000003a702041c1310290202230d030d0f01010e0503a502053e2810140e1c0d1b030a0503a30205000002f902031f3b0408541006620e0a013f00051c01000002d70201000001f30228154f5b08061151161a0f021700084a010001f103000a750101e5020100050021440101990210550d10040804290b0814050c050200130019100103030600030306000800060401008002030600020306006d020100000203008013002a0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)
  have cert224 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨37,1,true⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert222 (.cons cert223 (.nil)))
      19 458 0x1b7c9c0a373d3ab8501c0ece49101aba7829923bad7dd01b4caa68701c790ede301839ad8c501d0b491d1018cbdfcb30a2dfe03f703020089158490f5c5db0ce6d4d89d9512dfc180e6a115bed9fefad10583e1c4a9c5139a8a8a9b970ed0eaa0dca306b3ae83b3dd0cac9aabfce9048ede8ed4a30a04dbfb8101a193030200890181000878013da199a901a0fdc28f0193b0b09326c7a0b318fa8eb77cd6b79d53ef81a901b7cbaa8f01a9fe989338d4ddb10a09a79e17b70302008902b9dd9ac6e50186ba9dd59903c6d49dba9f2ce8df9cb302ed82df81b905039097900199d4030200895f000a4b01019d560082030303030500030305000184ebfcb973a5f5ab0201cdcc8a6ffe0303008923000f14016f02010300061201000002030400090101051001060c010600030300050a0100800303020306000203060b000f018f0101b9c4edb901cbf091c30201af8e886ca80303008958b5e894953fefc4e5d70253b9d9e806cdfc27000655010184b28fb30186efe2dd018beb89b101b3c5bed101b8c0e5a501bafeb8cf01c9f0accb01ccadfff501d1a9a6c901d3e6f9f30a0188fcd062ce0302008945cfc4c2db3cf7c4bca90247d99ea506a79a030300895300190101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have cert225 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨31,1,true⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      18 230 0x1aa859cb32baed2cd0194e9c5815fbcc9a115c3b8d54aa0f1ef1fe9c38b54c6fca50acdebd93faba4f30a0494ae0ff60302008912d8b8b6e4c115d8fafa96bf1bda8080fabb24ff9aa09b9b049d91908097079dd3d3b29519a0e2e7de891ca1a5ab908722a2aab1f48325a2ecf5a6810a01f5b1c17aac030200897b00072601067e010764010512010001bf0300071e01b70100143c01019b0200071e01970224050b16270433010808080402030e050200000185020100000000018302010022000e1001051601008002030080060006040106000303020306000203060b001e0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have cert226 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨31,1,true⟩,⟨47,1,true⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      24 156 0x20307eb04070005530106b7020005080106b6040204000e4c01054801bf026d251c111e1730012e0101010c0503bb020300000000039d02161c0f2f0f310e0101010a0503990203000002b102010000000002a30201003a00051001102a010e1a010c1c01020300800400051c01070e010303020006040106000203008006000a10010191020100000203030306000303060f002a0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
  have cert227 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      24 154 0x5e1020300051001e00402000400073e01000002030593040700125001134001020300800400050401073201000001f10273190512022e0301080606010c1200073f01ed020100040007100100800200080e01020300800203030306000303060001c91000051b01c1020f01b60315093d182801010a05020000000001bd1600050601a101000506019b020100000193020109002d0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
  have cert228 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      24 211 0x2bf02320c12150866011404050a0502bd020300000216000a018801910215273b01a912180b020805028f022f01383d3f33020202010a05041d000520018d01000544018902320e18146f061d080b1810080f0306011005020000000002871b00050601f70201000001eb02724e0f0513130d1c3c010a05021500060c01000001e90201000700051c0108100101d702010000030303030600030d000508010080020306000203060001c3027d25481a4c126b070c010a05020000390706010e01c308382810101808010e2c00300101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
  have cert229 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨31,1,true⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert225 (.cons cert226 (.cons cert227 (.nil))))
      17 537 0x20312e201a000821099eee1ebc908deafa885b70cd6add8ea9306b8a696adf30ab0a4c792cf02f4e58dacbd0edce09fdad107a1a0e5f4bf0b999f96d99b03dddfdcf3890a05d0edd401b08703024e000603a20105039e01a28ca1e3018fa7b29d69ddd39101a3f7e0b17eae81a56bc991df01ae9ff7bb019bbb87f575f1a8e9638cb9a30a08a5ec19cc0302008930929defdf048e81e5a0bb02b6ed9dc6f505fcf9c8f8e904a5e5819fa30502e4dbbf01a7ef5b000a01ac0103030600030306000601a40119d30401000000000ffb02000002030ffa040213000a02c2014199cf973cb7c4e932f3b08d019a868dad0190c1f8d1018bdfeea36f93b08f6ab1a5e160ed91855c8b86d70a07bee616b3030200890891c1bd8bb909e4e79eecc70d8bb2e2aee30ee4d6d5cdc3128ba2998fdf13dec7faf0ed04f6f29cc4c106ca97fea5cf09f0e3c1e7eb0bc489a3c8f90a02e087bb0199ca03027b000a01bb01020306ac6e0082030303030500030e00050d0101ad600082020302030500020305004382f7db6d8fd3a50df587b90195a4b7d93689ebed6096c7b701a9aee9f32087c2bd74a0f9d1019eadd59b0a02b8aa0d94030200890203000047affedbd957aab5fbf30255c9bcf706f1ef5a000642015997aebb59c3e5e902018dcc8765d5030300890303050001b2d8fbdb77aeffc9027be2b962f00303008944a2fdfef35bf3db93d10246cb92d306cced0303008940001f0101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have cert230 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨31,1,true⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert229 (.cons cert228 (.nil)))
      21 251 0x1a1ebcbad18b091d36ca1a49f3ddaacff0191cbbfcb089085f150afbad57aa883fb1ae593c744dddced0a09fead20890302008903033600065c010203008004000604010601000701860110dd0200050f0110dc02000650010ded02000508010dec040200050007100100800200070e010554010203030306000303060900060c01c104010300081901068b04010000058f0200000203058e040200001300053f010304ef04010000038f02085b731717260c12040101010c05038d0203000002030080000003850201000002eb02081703226419340e0c010a05020000000002e502262b04463e02050201010a0502e102035100230101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have cert231 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert221 (.cons cert224 (.nil)))
      15 795 0x303018ec694feacfb10bcf0f99fb503a7bbc8cafbc502ffdae78d88b90183c89f82edad05befafddfe704b7a9e296fcfb03b9a0be91efb501bd8df687d4a93f84d282c6e30a3ec904ca01f14c00064a010df8c6f5b7d304bbfdb79edd03ab8aa6bdc10c8c918c84b10afb9dfba39501bed4bd8a9f0ff49af6b79b06b7d1b89ea505a6dea7bd890dd2b4d4f4e30a128ba01bf106a544000602810103030000000005eacdb2dfcbf30681b095e3b38106aef5dbeb819d01bc92b3c0b18101e9d7f9c7ff9d0280badccbe6ab03898baee2d0ff039fee91e6b88d03cdb3d7ee86a903e496baf1edb70a249a03d201d253000604a701040045ff9cccf533cafaced30ee2b6d28f168debb3ff3ce19cc8ff2aacfacadd07afa3e6d540b6f6f9f71bceb2fdb3099a90ff910a03dbbadb0195be3c000601e301d9ca831be9a99dd5028cc8c4f916daa2b3e548b9b6eccd3bcb86c09f39f0d9c7cf2d82a99ba113a5c8c2c506b79896970a089ac614ed36000502cd01c6cb9f8ea702b8bbbdd2e30791edc1958d078d92f681a102af86a7ab8b050381dff7018efe25000601ba0126a3b282c72fc695b09d428bdc8bc93fc0a7c3a106c9f98d890fecdcbadf47bdb0cce305a49ee8f517e9e5c4a1218cc8f1f70a02b3a5af0186d33a000502bf01d7d8b3c921e192a99f12b89183872ee7f0f4cf1fbeefceb73dc8a9c48d0fcda5d1c52dd6dfc79b1eaddea1833cb79896d90a028afef27fcf0302008928d780b6a743a5c3a5b92d86d3f2991287c2fba147a4c8d9c516b796b7931f96bdaef739e5809e8923c690eae93e94d3d9fb0a01eb8ea77dc10302008979000f0101050401030304000cc3c8e7e882db0595e8c7abb38d03e4b2afa7bafd06838b97fda18904d1d4fff9a8f90acdff88b280b706b9dcc0a698870cb686c8deefc50b84d0b0daf7b503d6f0909ea7e70a0dc602bf01af03020089020300003cc3fe83e5568ac098ff0201e9ebe975ba11f003030089000002035345008203037a0008370102034440008210afcde292ef0fa9d28ab5cb12b0f3fddba5058df0d8e799089592cc8cf30501a1ecf463ae03020089030305000303053600180101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have cert232 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨29,1,true⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      13 157 0x203018b5f00820e8af0b2cafd0dc4ba8cfda904d8fae698ff04c1be84a9e30d95c0c99ef1050197adff698e2c00062601050003030500259589c517f7f6c11f89e3bf2dadbdbb34bfaab90501e7fe0bfb03020089030300007302012b001150011f400115c4acdb199fd3b72cc6fa991b8da6e52eb4cdc70501ae9c0ad003020089020300000203008002030080030306000303063100100101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
  have cert233 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨29,1,true⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      20 137 0x37bbf2e92fe6ad8537eee6f30ff7b9d717fff3c50503d4e70fd5030200890203000002932400063a010283020f10260b1320580a00163a0101cd02010400062401000001c50201000001a902010000000001a502292f2b222c020801080502001f000e10011e1e01071001060c010600030300050a0100800303020306000203060b00220101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
  have cert234 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨29,1,true⟩,⟨43,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      24 136 0x651010604010601000e2f010501830102ef02000601850102e50225131103160f562504010a0502e1020313000614010201000a3001f502010300064201121401020100050a01060601030306000303060001bb0201000001b502202d0357064d061e1f010a0502000002030080000001b30201000003030000000001ad02013600290101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
  have cert235 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨29,1,true⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert233 (.cons cert232 (.nil)))
      24 225 0x203099c0194008201dd8c8e8dcd0593d3e8e3c103939cc8fb9706eef7d68ebb04eec0b6a6910503dbdfe3019ee50302008932000a110107a77d008203030700083701020304f96f008202d195ecbdc502ee88ed9de170b1f9bf97098480c999db0786a9d5bb91050286a7d87ebf0302008903030500030305000fddd69f36e68aab17f7a7dd12a283b92bbbc1e30502cdef0dcd0302008902035700123001019f02180e5e1b1f132644020d0a050200000000019b0201000001850201001f00151001060c010600030300050a0100800303020306000203060b002a0101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have cert236 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨29,1,true⟩,⟨37,1,true⟩],175,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      23 143 0x978010c0190010a6401c302010300063901095201b50223122d0d04162a03090202010c0502b302030000029d020c3d133e0c0607212006180605020e0502002b000525010000029b0221021d26030b141305010a0502990203000003031900050c010b2201061e010000000002810201000003030c00060401060002030080030306000303060d00280101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
  have cert237 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨29,1,true⟩,⟨37,1,false⟩],39,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert236 (.nil))
      23 201 0x2bdbe7f5010883b121940303008903030000120006100115e102000e4a0112c9040104000f01a5010a1401050a010606010a01870103030200071001e904010300066b0100000200050d01d90401000004970700060f0196040200052401048b0200000203048a0402000003db020503022701a5050e1031240c010c05020000000003d302160d51180c090a0548090a0503cf025a0323200b0d2810160f032404010e0503cd0205004b00050c01030306000305000508010080020306000203060900280101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have cert238 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],505,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      34 129 0x20300800400063b01075301053d0106910200056301ed0100066301ec04020000010600810900052201e10100062201052401072c01074b01082601b10401030006330102030603000a2b010506010203030306000600050d018b0401000005850700050801058404020000020300800303060003030203061300400101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)
  have cert239 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],403,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert238 (.nil))
      33 124 0x2030ac50600057901061401071a0109d10200061a010c3701064b0108cd0401000003030309000b2b0107eb020005080107ea04020005000b16010808010203060300091a0103030203008000000800051501f304010000020300800303060006cf0f0005080106ce0402000002030303060b003e0101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)
  have cert240 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],333,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert239 (.nil))
      26 113 0xb70010666010c16010c46010861010746010000020310f304010009000538010fb902000511010fb8020006380100000ea104000508010ea0040300051f0100800303060006000621010604010600020300000bdb02000002030bda040200000303030306000303061c002e0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)
  have cert241 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert237 (.cons cert235 (.cons cert234 (.cons cert240 (.nil)))))
      18 306 0x203019ff6c0aacdd301a2dbf1f390e501a8a6d584978901d4fcee8cc9a901dac7d19dcfcd01ddad82e692df01ee8dac99a5cb01f0f2dde1e8dd01f6bdc0f2ef8101f9a2f2bbb2930a01feee08ca02ce5000062b0102bdc0a4ef95018889a28b8901e4e299ec972dade0d983018a86d8ba910539def72e9c082400057301061201020310c307a500820209000506010601850103030303060006000601870100002eed02000002032eec04020d000a0101065e01149601c2008205adb88edaad05d580dac1e105dbcce792ff05e8e580b5bb05efb18d86d9050682c98a01b6832c000626010500030305001ca6dcb72c95a89309b7c9bd348cce8111aeefab0507efc51abb0302008903030000002900111e01061201060401060002030080020300800303060003030611001e0101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have cert242 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨23,1,true⟩,⟨79,1,true⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      22 84 0x221e01095601070e01095201053c010f1c01df0100071c01db0100061c010a1e01000001ad02010000000001ab020100000203008003030600180006100106040106000203030306000303060b00260101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
  have cert243 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨23,1,true⟩,⟨73,1,true⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      24 104 0x221e010b550106490108510105140102030200093901a301000827010000029b0220122b09102f06050299020300000214000a3001cf020100000203008009000514010506010604010600020300050a01060601030306000303060001a502010c002d0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
  have cert244 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨23,1,true⟩,⟨67,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      24 139 0x203008004000b3701bf02051b6b0e3506125a0c0c0c010c0503bb0208170d4d0c04152f011714050c05040000000003af0201002b000a360105460102990200080c010000029504000842010a14010604010600020300050a0106060108240101cf0201000003030000000001c50201000001bb02010000020300800303060003030623002a0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
  have cert245 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨23,1,true⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert242 (.cons cert243 (.nil)))
      19 343 0x20304a101a4008205cba2d984bf08b2b0b591fb06c3d0a9aab502e69091dba977b085f3e30501beec8a76842c000c01bf0110d18ea713f8e1e305c5da8d15cccbc10799c3eb050296b40db71a0006019901082401579f0200050801579e04020400113c010b028d010b888fe11eafbe8512d1daeb288395971ca5b1fd0501dbd50bf7030200890203000002030080020300800303060003030631000701d10102030290018c00820ba89aa3c5f70aa6e1cfe1f30a919897919d09e685a5eff109d0bbed9f9b0572c5d264fb2c000f3801bd0185008205e391d1fdff05cde4b9d9bb099e89a5a7b510bed2fcc3a9148ef7e891a3055bb3e25e942900094701050d01018071008205000c40016b68008214c398e6bcc704e29997b7e3109f90fccecd0afee6b7cd8116bbde9ce3eb0542ebc952fc0302008903030500300006100106040105000203030305000303050b00200101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
  have cert246 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨23,1,true⟩,⟨61,1,true⟩],137,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      24 125 0xb0187010b7301095301a902010300093501a50100053501910224282b1e1701340404010a0d0005170183022201af090a050803251806030d02010e05021400060c010000028104000f3c01053001090a0105140106100106040106000203040008120101cf02010000020300800303060003030611002a0101000100
      (by decide) ⟨68, rfl⟩ (by decide +kernel)
  have cert247 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨23,1,true⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert246 (.nil))
      16 158 0xbb7e3a31ec3f48f12e1cc812889fcc51ca7d4b7050380c011cb030200890203000022000661010b7c010770010604010601000543010a230109e7020005300109e604020400065401020308ef040100000203030306000e00053901db023b0519186a0a1f1e11310a05020f00061f01000003cd0223203306021104211708080701010e0503c902030000020300800303060003030626001c0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
  have cert248 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨23,1,true⟩,⟨43,1,true⟩],481,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      35 139 0x3030203008000000800051501ab0401000400092101068d0200050801068c0200093b010f350105d90200060d01d80100050d01b90100060d01b80402000005af0700062701ae0100062701030100072901062f010523010529010585020005080105840402000500050801020100050e0100800303060003030303060002030203061100420101000100
      (by decide) ⟨240, rfl⟩ (by decide +kernel)
  have cert249 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨23,1,true⟩,⟨43,1,true⟩],391,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert248 (.nil))
      29 122 0xc1c010a9502000a510110350109a30200066e01083d0108c90200053d0108c804020005000906010c3901051f01df0401000003030303060a000b19010000078f0400050801078e04020400061a010303060003030203008000000000020306f704010000020300800203060002030303062300360101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)
  have cert250 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨23,1,true⟩,⟨43,1,true⟩],315,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert249 (.nil))
      26 99 0x30302000c7b0100800200064c011d9504010005000d34011116010f3f0108350102010005350106310100000200051101ef04010000030300000c850b000508010c8404020000020300800a0006040106000303020306000203060b002e0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)
  have cert251 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨23,1,true⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert247 (.cons cert245 (.cons cert244 (.nil))))
      21 197 0x20308dd03a2008204eecfe9daef28f0bcd5cb01cfc5a39ea5049ceef0afd905c3c3d6f8b30504d7edd101b2a60302008931000a120108990294008203030800083901020306e701d9008202d89acfaea703f683a3d3e372de9aba8d04c4f7cde6c101c1d2c4cceb0502cadec8018e8403020089030305000303050012afe2fd21c0bd912483a1bf2988ea9b2bcbcec90502cfe90fa30302008902030000005c001c1e01071001060c010600030300050a0100800303020306000203060b00240101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have cert252 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert251 (.cons cert250 (.nil)))
      15 352 0x1401010602b201019a0182020301a7018400020301b80187020301cc018900020301e9018d1e0005028f0102d201960400050f01ac01a000020304c801a80a00051501c401b9020304d501bf00020304bd01d000000203049201f5020303fc02861e000501d501b102950300067f013b008342c9fceed7cb60efe1c0d0f139ad85eecff129c297c0a2d501ffbbeea1d520a5a0c09afb0debb2c08bc72c91979284ed04cebbc083ed22f4a091fd930a03a3890bee03c74700062a01019682f7a9bf5ae9de93db01ade8c5ec95019a8ae88fc933aea2dac3054ba6e038f30a8f03020089000003032c000975018204b2b091bcbf04ca81fab39b01bbbadb949504d5eaeeeec901c7a3cfcfc30507cbcbb901ccb203020089030305000303050010c4a9c10102b4891ddc03030089030300000000020303030600034e00050801008002030600020306000303000052c3020000020352c204021900190101000100
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have cert253 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨17,2,true⟩],211,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      42 868 0xab5d8b4e505fb87d8cb0abefdacfb06b2e5a9cf0af6dafdff06bc8aa1e506ced49291029483b5f706d7f98aa7029da8ae8d0a76e4bd01a2e00302008909bb9eb4ab0c8f99c4d1026eb4e6019ea8030300890a97d0babb07f0a2c2b5026bc2c1019cf463000602ce0105b3aaba8edb148da4f3ffe50197dae5eac912fca6bba2d106dcad8db50ee0d6e6febf06a9b7beb69b1583b1f8a7a5028de7ea928910e7e2a483930a619ec9019c9d030244000605a80105f0fbd19101fafec5db0264af8c019af003030089020333fc03d900820403050007ceebdfe308cfdce3f50ad1beec990da6b8a1d501ef839d9502eff4a1a708f59aba9309f68bbea50bf7edc6c90cf8decadb0a5cb2e90198a45a000502e101deefb1a9078cf28b970da28ecbd708e7969cc701c39bd0a30baab5b6f502f7dcdeed0cdef6c5bf05bafbf99b01e8fed3890a56d2c301959c38000501aa01f8e0efed02fdcafacf0252d8bf0193bc0303008907d2afe6c10aa6fe91b7029783dabf04b5a3e2f309dec0b8df0cb38ee3d501bcb6cbd1049184f6c709baa1ccb30c8eeff7a90a4f80a90191e30302008901c5f49bf104ffd98dc7024cd5e6019092620005029d01030203050003c2bcd7a708b09092b904d29ffbf901d5cce1c10bb0f3d7e502e5b086930584f6cfb709f2ca8ac90694d9f4890b82adaf9b0a47e79b018e860302008908a6dab8bf0781ce80cd04b7b590e90ad89cac91088e83bcad06e8f784bb0cc3c3c1f30b9eb78a8108d49e9a9d07af91e2ab0a46a4ac018d847b000501ea019e89e8d504e9ca9de303b9e294e305f4b8d9c704c4d0d0c70ac9a892b906b9eff7b90cbec7b9ab0b8edfb0ab03da9fe5b90a43b3f2018cc4030200890a83c3c8df03c1d2b2e903f78793e107a2ad9ba107d7e1fc990195f0e6a302b68f898b09adb4fff909e2e9e0f103a0f8cafb0a3e91b3018a8e030200890203020303f203800082020305000c83aacd890cfcc8a29b0238aaaa0185d00303008904d590cabf0135a29d0184e4030400890a9be2ecfd04f882cda307e9d99ad30484dfec8b06f6b6b9bb01d2d699e10aa7da81f10583f9e29707f5d0afc702d1f08fed0a328dcb0181f8030200890c80fb86a50cfbe38acf022fe5ee0180e4030300890c81a7d7fb08be94f6f5022e93c07ef40303008908fcfdf2db012daf8b7ec60304008902a100510101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)
  have cert254 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,4,true⟩,⟨17,1,false⟩],19,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert253 (.nil))
      32 702 0x1cfc49504a3cc8f0213cc01f067030300891184bda2e0cf15d395cacec541d4919af50dcef4fcdadd16eca5ccb6c91bbafdf4a4bf18e49ddaa8c71db2f68296bd08a1b4c8e2ed0cf08cf0d0e30a2ca0de1ff305a955000603bb010400040303031982c01bb80082000000000ce9b7f2a70d9eccd9a50202b7b6dd01cec7030300890598fea9ed0ad98eebe70202a5c0bc01c9fd3900050196019bc2eaf3089c9dfd9d02028deee901c8c30303008909bc8ea0d1039484e09b0201f8b5d901c1d60303008903a4faabb30a87e2eca90201ebe1b701c0b20303008907d593f1830ce7b88aa509d2e9b0850ba0a1f7cd088bd39dad0d9df7b6cf03e08ba7ef08f2afc19105dde0e6f10af08580930a01dab3e401bcd6030200890a87c1d9a307eaf2f7ad0201cda9e401b996030300890bcbb5afb703eebcbabd0201c1bacd01b6f80303008901fdd6b99308dfd9cdd108eac8e9e909c1c2cba909ccb1e7c102f59def9b0395ebc3e309f7eed8a10a82ddf4b903abc9fc930a01b4bec501b3df01e500053e01f484f28907b3c6bfa70bebe0e6c70781edfa9b0bba88a1bb06f9c9eed906e981d7d502a8c3a4f306e0ddcc9302a09f99b10a01acc1b701b0da030200890bdde7ae9508b2aa93d30201a1d68f01afdc0303008904c59bb2ad0b82d793d30ac4b7c9bb06d2baf7fb06949bade30cd1d78f890b96f8b0c1049b9d858303dcfdbaeb0a9ab99c910a0197cfb801ab880302008903030dbedc87eeaf13aca0d6e7f10ad6d4f3abad02bbf5dbd5e50e96fef9c8e91484c3c8c2ab0eb4b59fbca714a1f9eeb5e90bccae8af9a511b9f2d9f2e70a5d8f8401aa9601d60008530104e3b1a48701018ec98301a8b80304008902c4a995c10d9ba4dc8f07d6edcfe303defa93af0bd3da93e708f1becdd105ddb0b5b102fb94ef9b0aeff4efd3088dd9a9bd0a01858e9801a7cb030200894f00390101050401030304000400
      (by decide) ⟨9, rfl⟩ (by decide +kernel)
  have cert255 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,6,true⟩],31,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      20 1032 0x1d9c7bf950384acedc30206c79810b204a212000505bf01d3ebffe59d37f4f182e301d9e69897ef5bd283b2cf10d3c89adb61cc9be5a16dc0cccac501beb9a0958b73bae4fd9701c4b3b8c7dd0a01cb9ef85ba4030200897fcffba3c95af39990b711b9d4ea93018cbcd9bef343839598cf1ea6b385bd2ee9c8bfd10a8ce6acbf01adc384b39b0188e6a2a0890a01aef0f956db030200896ed5f6f693019ea4bbd2ed10d1e2dfa143eb87a3c101a38890dcf501d2d6d5b9cf16cead8beb469cf1e8c501a5b9fba1f901d588bffed30a0198c7a554d60302008919d3e5f69f77ced4fae146d4d0d6e50198e3f3918567e9eeed8901c5e4ddf1cb32f6d185d70190f1c08a995ff7bbe69d01bdf2aaeadf0a7be2f350ff0302008974cdc4fd8d7bf9d596f3018ad1f5cabf13a496ba9f21fcb6edeb29a8c787d155b1a8a2b55cddb8bc9b6bb5d8efe772e1e989cd0a62ccce4ca20302008954d69bcc831f86a980fd01a0d6a697f10da7a3ee91018ef7a1858559a7aeb9ff04b7e1a4db01bbd7d186d550b7ebf0c91ae7f9a5c30a55d5b948a5030200893ebdd1ca856fc9fbf0fb01d1e2d0bee72fe8ebf9c7019281c0c7b301c38deaeea90ff8a3fded4184cea4e301a39da2f2cf01d4a9cd99c50a4bb892478c030200893ffabfeafb01cc8ebbeb850ad6ef919979a8b9fdb901a4e0cfd0cd4484e9a3d701c6adaa9d9365d1c3f09d019189d9c3b130adf396bb0a40e88f43eb0302008953dac7dec701d7fbe9e9b906dee9a59d01e3f4f7ebbd12d7f7a7a10196f999b29301e9f1beecbf0181a2fecab1019cf5e0b39534a7a091870a3bbea041f2030200891dbfcac2a901aeadddaed701e39aa0dab301b09ef6de9301e58bba89ef018989eac99d3adfd29fb101cbcde58bdf13cac68abb01a4b8d8f6e90a35bb9740fe058000160381011202ef0105f49e9efd06f3dee5f70203faf20d8603e50303008901ae97e4c1d90197e9c0b7db020192c2fa4fb00cd103030089000001f294e18f02a582abc1038addc0a50284f7dd9102ead2f1f5039dc0bca705ced1fad30681bfc58506e79ad9e9079a88a49b0a02e88e0bbf03c5030200890303040001fcfaa1f707b0edf8c903b1d7938501869d8cb504bac5b0a502baf9fdc305a4b3dfdf03a4e8acfd06d990d0ed04d9c59e8b0a0289cf0abe03b70302008902a49eefbaad028298fef5a301be8d9deb8f02a8e2c3d5cf01e4d6e2cbbb01c2d0f286b102bc87a685e5029a81b5c0db01d5f5d4b6c701b3efe3f1bd0a599dcf44e20c8201f50006640105f2dfebc702fdd7a9d904c785afb102aaf7ca8903f4a5cfe17f9d8df305dba79efb02e69edd8d04afcce2e501bac4a0f70a01b18e0984039d0302008924c295a3ff7595b3a2db5b90d2c5d52787918bc90d82b0aec30541849e3df80bd5030200896200110101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have cert256 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,6,true⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      31 596 0x4eed8f19101cfc8a5db020a9fe414ff059a03030089168da3a79f22ed8bfa9b07af8be2b50bcf83fe892bacfcb1c30501ebdb8164d6030200891bfb88fec525aeb7c4991d87d5edf70cba92c1b30493b0eb910501cdcfb262a7030200890494e4e3b90a9f97ec9d01b1cca1932af2add69f2284e28b950501a6e9bc5e830302008926aa82f5db07fbdddec720c1fec0a916b2c7b8cd2ef8e89aaf050184f2b258c6030200891ab3a8c1951c9dfcfac930a3ddf2c71d93a797a33199888fa10573bbc253f60302008915d3bcd3a333ca82b4ef2ed98fa3a124f7a980852086b5eeb70565d6e652c40302008907abb4f99d0bcdba9a911697e4c1bf2bacb9909b35f6e3b7c90557addd4ee00302008921cee6c1b105f99adab51ef8f5849b15dcb18cc72edc8bb6ad055096d74cc00302008924e08bc2ff31cbb7c7db0ca083ebd538818dca8912d5d9ee83054887b64b02d00005018b0139f9969d9918eae4fa9d278784f89308a3cca8df16bfeca6d5053fb09548c30302008912e2958aed10c0acc6a12dde828b8f2cfdb4c9cb0eff91c3990538a0d846e1030200890299ae83cf09b3b79ecb5de4d6c52aceb891d921f8e5c9d3053091b544aa030200890cb2ccc7f72793aeeeb317efc1dbdd34c3e081d1259ff2eefb052ab5ae41b90302008935c49ea6ab16f8d690b725cadcfb9907d2f285bd16a4f8f09f0527f98b4092030200890fd9a8c3f117d2ead795059de2ebfb1bcfcbe0e7099ac3f5cd0525dab03fc2030200890ec7aea1c51fcf90d3992caab592d70ac585c6b317a0aa85f10523d0da3ea80302008901f4003b0101000100
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have cert257 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,5,false⟩],17,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert256 (.cons cert255 (.nil)))
      30 699 0x3102008505d3978bf29d0dfdf3a483ef04d4d18c81a5034afa03d501a15b0302008922000605c0010062fbd42fda06fb02cb0303008900000188eee69b0287ec9fb90485e791f5058ec092ed078cbb85a957f9b59306d1ea8cc71da8bcb1029ba3aeed039aa0e88b0a21c202ba7b030200890dbaeda3e7c70e91d89b86a90fbfae89c3ed08cc9cd9e8b109f9f2c8a5f50ad0ddbfc4d70ed9df8afda30fb0ca829c8510de9ff0d9c911b58ae7f8ab0a4bd78429dc06af018e000502e001030400030304000203058e97f5cd0495f2aaab0209f4a2139204bb0303008928dac4cafb3bdfaab1a7269f93e38145a1dda4bd2fe1c6d69705029fabde678e03020089348ea5f4e93687b0ecd52a85def0fb1282baf9c70680e8fded0501d9a1895eb00302008939ee8e909503d2f6b59944d1a999b732c8a1a5e329c3ddabf90501baf8de59d40302008938f1feafaf0de7a5999312fbaa8fe51da3b3fd8922b7b8f3db0501a38a8057c6030200893dbfe7c4fb0fe489908f14bff7eca91df7d5a4dd22d3c480f7050184a7c15301ce0005460108b996dbf94388dd9ccd02e8b29ed316adc9deef209095befd0569b3804eed0302008920d788cbb72393eedfe33c9efcd7ed24b2a1e9f93dbdafe283055bc9d84ade030200890ecfac818130c89fed8504efe480ab41c4d9e38715ec9df6ad0550d28a49c0030200890fc2cc8baf06d3b2f2cb1decc0f8bd029be6a69919b4f4ac8b0545a4a24691030200890396dd88e3369e8efde70187c9d8a12ae0acc9a53fccde81e7053fcbaf44900302008921bba2df9523bee7d5f90b93e0f58724c0ca91ab0c95c3b0b905649a07ee030200891fe7a79cb8ad07c2a8dbecd118eefffaa2ff10e2d5e4df8b228fad8395b905399390439801f5000625012dfacb818b13d98dee9740d5bdbf8906c8afa4dd33c4def5cf0532a1e540cb03020089230037010100030300000500
      (by decide) ⟨8, rfl⟩ (by decide +kernel)
  have cert512 : (⟨[⟨3,3,true⟩,⟨7,5,true⟩,⟨13,2,true⟩,⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      20 192 0x3036cd8f08ed5bb011eea039b01be0f0006140107efe899a6e70108f4e013c904fc0303008900000303000003030ec50184008207f8c99ec19f0102a9ca85718f2d000c4301050901cd6d02000e11010283600082030307000b1f019c5700820cbb90c7a9a70165a69d4ecd030300891400060401050003030183e3acd70143bec3459c0f0006340100800200060c0106000200060a0100800303030306000303060b00091a0126caccbf013ab9ea41a90303008903030511001e0101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have cert513 : (⟨[⟨3,3,true⟩,⟨7,5,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],181,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      23 173 0xc019101093901eb0260201b0c1e211c20151e182e01020e1100074e01e7027803030b020e271b2f020a0502e102030013000e5a01d502104f06061e4a1010100808010c0502d10203000002b90229366f015008321e2e012300051601055e01b70202361065193d0602040301010c0502b312001a2b010297021b2b22720b1a11100f020a05029502030000030317000b0c018001000604010600030300000000028702010c00270101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)
  have cert514 : (⟨[⟨3,3,true⟩,⟨7,5,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert513 (.nil))
      24 140 0x35b0fcb90103d2dd16c10303008903030000001300051e010080020006400144830200087501140a01116d01060c01f90401030008350105e10401000004ff0800060f01fe0100061c0104ef0200060d01ee0402000004ab020800050c01aa04020300062f010303049f04010007000f0c0100800303060006000606010303060003030607002a0101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have cert515 : (⟨[⟨3,3,true⟩,⟨7,5,true⟩,⟨13,2,true⟩,⟨31,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert514 (.nil))
      22 239 0x30317ca81f483ab0148db04e901f1030300891300080401000003030bc101c8008202f9f3f7a2e50102e396a77bca17000e1d01030306ff969ea6950101dba4a66be70f00082701060d01069b7f00820303070008580174eac1fd0178f3e955f00a000a420176d9ccaf010199f1099e0a0008430138b3c99ca7012a94f3bd04eb810d000643010303019161008201a1f2a0f3c50145e1f747ae1300061501050003030500168fddfd016af6088f030300890303000029e28fd98d0122e3dc8404d183240006210153b2a8d50131c7f14091030300892694d29cbb011ecbaf8204ba88030300891f00290101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have cert516 : (⟨[⟨3,3,true⟩,⟨7,5,true⟩,⟨13,3,false⟩],17,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      19 376 0x3030024f702c97f4c0900071c01a0be83fdbb018aea81a9e90203e08e09a402ab01921500064901030300000587fac2b301d7fe96910225a4f41da4058316000601e301040003030ce1d498c304a0c6ddc10204b3e80eb1048e0303008970ded9b1850165a7ee45800bd827000801f7010ad4d9bebb03c6f394e90204f0f10db803c31200056d018fb9bbb0cf01018dc9e548b00ae90e000629010c93eeaccd0989bf99cf020dab02880189030300891ccdbed9dd9301039dbd0bc103af2300061901409a8dcdad02d6eb9f9f8f026491ed40890acb1300062f010a9a89a78b08b69dc2b90201f9e0099402ff1200054601d3e5f0c3b746ccd096bd024898e337db09fd120006410107b1a297bb07bdfb92c90238ead433d709d20303008903030bd49598b30df7919dd10257a106ab02c60303008901c9adc594fd012085b82bbd099b3b0006180105db9fa38706f6cfc18d0218d89026e708ed0303008916002201010040b0ddb703b3ad1eb507e80303008900001200
      (by decide) ⟨8, rfl⟩ (by decide +kernel)
  have cert517 : (⟨[⟨3,3,true⟩,⟨7,6,true⟩,⟨13,2,true⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      12 268 0x33e7a5e3b8c5b111a2b7a192ecbb0202c67b571300051801dbd88fd9c1019ec8859deb0221bbd727d4088a0303008917000801e8010fc492fb3ab4b5c10249bd05c2029e0303008901dac7f7bec10118d7d4249507ea2100060187010ce6f183f904a2a5d6d30208a5b9bd01ed970303008907dda9e3ab14effe92d90206cdc7e901dfad030300891abddca2e51b908efd970205ded5be01d3d83e000728010f7b0145c981beb8dde91798ab94e89fa3027a54481200083f012afacd939507b8f9ccb79f0210bae91f9407b003030089000008c0cdfae7010685cccd01d5d10303008904b6bde1890105a092a601cabe0303008903033d000c150103030303040003030409000e0101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have cert518 : (⟨[⟨3,3,true⟩,⟨7,6,true⟩,⟨13,2,true⟩,⟨31,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      22 380 0xfc3d7869f96f11db38fcfe6c093020ab101e97e1400065b01000038e8d4c2fd014dfec838c509de0f00062e0112ffbae69b06aabea28902158c8e33e10303008905d2e7919ee703ede4e5f1cd02068cc0a602baeb280008580113cbcedcb30d97cae7910232dece2eda100008580112b98fd6a90693859ce3020e96de9302a48612000501b0019ea381830c88bc9e810215828b28df03030089028888b2ff8d0107dbe29d0297ac21000801cc010accf5e5bb03c4a7a1e9021690cd249103030089030305000dffc7bedb11fccea5c90211a2ea20ba0303008901a786b1faf90107fb878c01f9a93a0006300103030ff1cceb8b0bf9ca96d9020bc0f61cca030300890894c08aade106a0d1e9f0cb020682fe9b01e9fb2a00065a010dd9eef28504c8cfd0d70205c3cf8201e3a30303008910aaeb81cb0c8cd49e990204fbfaee01e092030300890db3a9e3c311e399dcc102078aa2189e030300890ae288ffc6ad0bf3ffdaa28f0204afaba401d7bb030300895800290101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have cert519 : (⟨[⟨3,3,true⟩,⟨7,6,true⟩,⟨13,2,true⟩,⟨23,1,true⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      31 342 0x3037eb4a19da1015dffdf02d3870e00095d018bdfb4eb012a9cba2fa70a000812014f96e983011de9ed29f90a0008120135fdf5e30117a3e825d70a00090194010366bdd1d30109dfaf21970b00055b01a8b6a7be9901058cf5e8028fcf0d0008360104cab5d69d0107b9dfaf0287ee0d00055901fd9d89fb010997cb1eba0303008902cfaad2bfb301059eba9502849c1c00092501def6dfab0108f3921c920a00053a01e1dca6f4850105bf88c101fa920d0006019101000003bbfe90b3010887ff1ae40d00094901bea4c7a30104bcccef01ebd60c00055701d3eab7ab010599e916f50a0008120129abc7e30104da9a16810a0008130104a9c4cabb0104adb215ca0b0008460103baecd4c10103a7ebd701d6f80303008978b8e6b30103d7a514b2030300890189bfee9597010391ab8701d4fa03030089000004f5ababcb0103869613d60303008903030545003a0101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have cert520 : (⟨[⟨3,3,true⟩,⟨7,6,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      38 511 0x3a0d8aedf018af2e4f50207e4f11bbe100008550107869fcc8f0ad5b1f3e50204e2e5ce01f8b00303008964bcd4b721bef1bd0203898e189c0303008910f387a9a30102b698e601f3b435000801980105f28fb28f01fbafe6850205a2df17df0303008914000502c8018de091fd0a82c7b5df020481898b01ecbd11000502c8019586ceab07c680c7a90203e5ea8201eaa60303008909bcccdecf0bbcebcfa50203a0fca001e68f27000501d401c9a7e9a10c96b4d2eb0202e7d6d401d9100005019201258ea4f70cafb6fd0202c5e412d6030300890499848a96e50102cdb69601d5dc200008029201048185f3af01ab81fbe50202a5cb11ed030300890189b3cbc1d70102ba9df001d0ff22000601e80106c4b6c7cd0abfb9c7cf0202a0f6c401cfbe0303008905abea96c305f8a1dfb1020289fbc301c8b30303008906a1d7b6990ab3ef97930201fcb4e901c788030300890c92a2afdb04868bbac90201e9eaa101c39d5400052c01ef98b5850af8afc1b70201dbea8301bfcd030300890bd1f1bca903f0d0bee30201cf8fc601bda50303008907abdee6bb02b99fcce90201c19e9e01b9fd3d0006320103030500058b94d48305edaff3f10201ad8bdb01b5e9030300890af2d2ec910bf9c2febb0201a2aa9401b18003030089030304fd979ef58f0ea1fee0d6c502019db1a901b08a030300894a00490101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
  have cert521 : (⟨[⟨3,3,true⟩,⟨7,6,true⟩,⟨13,2,true⟩],19,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert518 (.cons cert517 (.cons cert519 (.cons cert520 (.nil)))))
      24 434 0x9fa8ec138c6b483020f8e039e01f20303008908b387d3ea9702e6ad9bf8dd02029f9c0e900587270006130129969ac3dd012ad1a33dcc0d0c0009018c0109d2dddcd50bc49bf9a70209e9f6ac02aaed0303008905f8a79be90691e0e193020982c4a402a2a7280005018301b5b1f7f70c8fe2d7dd02088dcf99029ea70303008909d3acda9f0bc4b6a3950202b2871efb03030089079cd18bbca107cdcea7808b0201bcf2a902939c3d00081a01058ab0fc8505ed8ed6c70206aa88a2028cc012001801ff012298f1992681e7ff0214f002f801bc030300890be8d3c7e49b0103e0950e8c0496030300892500060a010801c001030328fbe1dd28a2e2eb0201a2fb07b302cc1200065a0100001288b89aa115e9d0df9b020dcefae90291e10303008916dec2a5ab07ca968cb9020bf0ba8f028ba90303008910e2ace8d70dbeedf8e50209d1c9dc01ffd8030300890ae6f2f0e903ccfbd0a30212c5a121895400061a0105000faef8cd83058fd2ef810206d5e6e701e49b14000518010308f7ad95d30af0c3b2b9020585fb8501d6940303008903b5f3e8e710f8e4cedd0204d0ef9601d084030300892d002d0101000100
      (by decide) ⟨9, rfl⟩ (by decide +kernel)
  have cert522 : (⟨[⟨3,3,true⟩,⟨7,7,true⟩,⟨13,2,true⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      32 278 0x2f7fec4ab02b7d294b9020f98cd1adc069b1200054001c08ac5970102ddb5f3018093030300891288db94b301029bbf867ac903030089088ebdcf890101e1ead173b703030089639a92c70101c49bcd6db303030089030304aac3efdf010194b9d866d54d0005790191b5a2bb0101889ff463dd0b00053c019a89bcf5017ab9eb62ad0303008911e9c4dd93016bd9b65ec5030300890bbf9d9f8f015fccc05c2700054b011df9f0cda50151e6b459890303008915ae82b8fd01488ab355a91a00053c01b797e7990143f0f853cf030300890496aecf9b014089da52e60303008901b48982d7013cc69e519e030300890a84b1a1b10139aadc50be030300891ba6ba87ad01319acb4f86030300894a003d0101000100
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have cert523 : (⟨[⟨3,3,true⟩,⟨7,7,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],67,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      45 538 0x51c5fba7f338a5c8ded10201b3da8670fa0303008915cce5a49f41b68bd9b50201a4f7bc6ddd0303008950e9dbcfd1559588bd9b0201949dcc6c9b0303008956ecbfed971cf9bff9dd020182afcf68830303008928c9b5cbe347dfd191a10273dcce65be0303008938bde380c112e9f6aaeb026382da628078000501a001d0b8b2b914f092e6930257a0e65df0030300894f95f798a537c09cd9b7025296985b220005018c0116c2ce8dff24cf8f80d5024dc8b15b0f000502980146d3a6d88b51e2f6ead90249a5ef59b010000501f001c683b2dd32d0a0e29f0245b3db58c70303008955b9afdda956daa4c1e3023bc8cd56fd030300893c9b97a1e7148987e0cd0233b0f952850303008908afe787b302e5a2ad91022fd0f050e3030300893e98caa39131ebe387db022cf1fd4eff5f000501b401f7d5f3eb0da7f1fbf90229a39c4eb60303008952fcc8a1f51bd4988ba70225ffae4bdf0303008929b1d998cf2af492d9c5022487c54b9e030300893a94f4aaad30bff18a8f0221b3e049e503030089398c83a3934da0c0aeb1021fb3db48b5030300894297e0c9bf1687f5c395021dcbae47c5030300892d9b8dde9d49a5c3ecdf021bcdbb46a5030300894098898b834fcf97d181021ab1a4458d0303008907c18199d502c0ab88c70218dd8d44dc0303008927ca92a9a747b59adb8d021798a742f3030300893f93ba8fd94fa2fda7f30216bdf342c60303008901db00570101000100
      (by decide) ⟨33, rfl⟩ (by decide +kernel)
  have cert524 : (⟨[⟨3,3,true⟩,⟨7,7,true⟩,⟨13,1,false⟩],17,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert522 (.cons cert523 (.nil)))
      20 440 0x38010085007fb004e401c0680c000701a101e4becccce376ea99c4a10bec9ca8d28b030cf7f4119f03c401c71a00074f0101a896e73e9808a702fa0a00063e0103e5acb7a9010180cdd636b107cc030410000601e50103bcd6cbb101949ceebb02298405ab02d20303008930c58db4a301068bce17a407870303008926000802af0103d6b8f283019ce8a6810210eb9d18fa05a903030089298aead3d70103e8a5da0186b410ad25000629010284fcf4850291a6f9d7022e8003eb01cf0303008902dfb48cbf9b010b928a15af058b2300071a0181db928ec52b9eb0da970202d9b0c276ff0fff1300072f01a8c7c7d301f2bfeaf10206ddb1118104c3030300896dede6f8ff5bf791cfd50201f8ffa167bc0f8a280006490101e286d5ab0285d4efb90204e3fa0efe049c120008710102b0d589b365c783910203c3b00dd5048c0303008961fdd29b9101a0e084bbdb020197d1ad59d20eab29000629010481adacfb049fdf8aa90202acfc0be303ed03030089429db58595016ec1e650df0df62300064e013cbaf6f30388e3cdd10201cdd209f303c70303008903030418002301010001de868dff06a8c22df90ad30303008900001300
      (by decide) ⟨8, rfl⟩ (by decide +kernel)
  have cert525 : (⟨[⟨3,3,true⟩,⟨7,5,true⟩,⟨13,1,false⟩],17,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert516 (.cons cert515 (.cons cert512 (.nil))))
      21 217 0x6c4f9becc0ca1da47c103040089030301f9b0c9b9f1cedb0161372c03030089139db8cc8b8b010394f609f302e72f00121f0146c6e3ddf7bb017dc9068302880d000875011701b7012501a9014d49000003035d4e0303734f0000030301a156000003030483600003030fe86a3d00832dcaa9f3bb0101eaa1e368f70fbb3100082d0106290102abb4d1faddab0106d601e0018a030300893cfdd1dbeb01739bdf52b90e8f030300892300081b0107d994f3e9b7db0103cb01a776030300890303030304000303041a002201010003030303000000000900
      (by decide) ⟨8, rfl⟩ (by decide +kernel)
  have cert528 : (⟨[⟨3,3,true⟩,⟨7,2,true⟩,⟨13,1,false⟩],17,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert258 (.cons cert257 (.cons cert254 (.cons cert252 (.cons cert241 (.cons cert231 (.cons cert230 (.nil))))))))
      31 371 0x203020302be8fe78a9b93029195bbb1db9901b7a0e480dba5758999b9f09d1b94c288f0a902b4e18ed0fabb278388bdfadf02c0cfd58684f101e6dafdd584fd01b9e0d1fcc5830a0193ca06f002b24f0005028001000303000007d3b9e5b90108d3ffaf01d5910303008904b787feb90107b9b28801cabc03030089069fd0a4ab0106bfd79f01c5da3400055b01e0a1bc9f0996f2b0b303f5b5e9b507f29aeabd02d0dea3bf0505a2e1ad01bd8d0302008901f8c4e9810785eab3b90aa880ad8302acce919305cee48add050499c2da01b28a030200890cf497e6b30103d383b301a8e4030300890ba5f483b101039ba1c701a5ff030300890297d99cab0daec086df05c7e7e3e504ba95acf50b939b98ff0502e1aba0019eb103020089059b9eee830102c4a5f90199ee0303008903e5bfd7bd0e86d9d6f9068cb4cceb04d7c8c7d30b9d81ccc90502a3bab40197de03020089008401c800300101060a010203030304000501010003030303000000000900
      (by decide) ⟨8, rfl⟩ (by decide +kernel)
  have cert1795 : (⟨[⟨3,2,true⟩,⟨7,1,false⟩,⟨13,1,false⟩],17,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      14 165 0x27e7fdbbff1ea1a80182cb17a90e0005530102e6d8d1d70883ce35f50c810c00062c01030302000601b401070601030202000504010303030011bed7e5efc1fb015b2d221c030300890303000001d3f99580d301798a04d501bd67030300892a0008040107270101d389def10694a52d97030400890e0019450110b2ac919613b5bb619303040089030304001200181a01060201040302000d0101000303000000000700
      (by decide) ⟨8, rfl⟩ (by decide +kernel)
  have cert1796 : (⟨[⟨3,2,false⟩,⟨7,1,false⟩,⟨13,1,false⟩],17,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1795 (.cons cert1794 (.cons cert529 (.cons cert528 (.cons cert527 (.cons cert526 (.cons cert525 (.cons cert521 (.cons cert524 (.nil))))))))))
      16 430 0x2e0100853af0c5d38faf3fbee69fa8a51594f7b58db7031ef602ad78491d0006200146fa8dcfa106b9ded4a5c308b5aaebecf90301d8ba069e01e5771a000631010303000010ccb1b3bd0ddbe0c2bb0ce0f09ce50306aff10c8d02e501a61d00050e0152eec02bd306c802bc09000858011da0cbd302b589adb101fcd7d99b0321e502bb7b4b1500050e0103b7a908f102a2018e0900061c0101b2f7a9aacb0182fbdfdff9022ccf98208405ab028f160007110104c485c173c00cc704830a000801ee0111a9bff4bbdad50101b3402a210303008908988b8a8ed10101ecc706c201ec7a03030089240007060103030003030306000501a3013001008501ddc6d585b6c901d58ddcefe6b74784c9cff7bd0344cb03c1019c59200007320106fbd20cd402f0010800070180010283cec4c3d902a9bddaf18b01ccd180a8a5035ac7ad2dd106e102c41c00075e0109999fd101a4c60ff304e70b00064c0142abaaf1168eb8fb02038edc08bb02990303008938eabdb6dd0192cf88a8e70207849fdc018ff20ec5030300890303040003030434000616010c92aae1fb10db9357f311aa030300891000110101000100
      (by decide) ⟨8, rfl⟩ (by decide +kernel)
  intro n hn ho ha b2 h3 i7 ga _ h5 h7 oy jz
  have gr : 1 ≤ n.factorization 7 :=
    Zv (by decide) ho.pos.ne' h7
  have eh : 1 ≤ n.factorization 13 :=
    Zv (by decide) ho.pos.ne' jz
  refine pseudoperfect_of_fangSpecifiedPrefix (ss := [⟨3, 2, false⟩, ⟨7, 1, false⟩, ⟨13, 1, false⟩])
    cert1796 hn ho ha b2 ?_ (by decide) i7 (by decide) ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · dsimp [Slot.Fits]; exact ⟨by decide, rfl, ga, by simp⟩
    · dsimp [Slot.Fits]; exact ⟨by decide, rfl, gr, by simp⟩
    · dsimp [Slot.Fits]; exact ⟨by decide, rfl, eh, by simp⟩
  · apply primeFactors_filter_eq_of_odd_le17 ho (by decide)
    · intro p d0 b0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at d0
      rcases d0 with rfl | rfl | rfl | rfl | rfl <;> norm_num at b0 <;> simp [h3, h5, h7, oy, jz]
    · intro p hp
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide
