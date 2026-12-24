import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
alias Qg:=dvd_mul_right
alias Qh:=List.mem_cons_of_mem
alias Qi:=mul_le_mul_of_nonneg_left
alias Qj:=Nat.mul_le_mul
alias Qk:=Nat.le_of_dvd
alias Ql:=Nat.pow_le_pow_right
alias Qm:=Nat.mul_pos
alias Qn:=Nat.le_mul_of_pos_right
alias Qo:=List.mem_append_right
alias Qp:=dvd_mul_of_dvd_left
alias Qq:=Finset.sum_le_sum_of_subset
alias Qr:=Nat.le_mul_of_pos_left
alias Qs:=ArithmeticFunction.sigma_one_apply
alias Qt:=Nat.mul_le_mul_right_iff
alias Qu:=Nat.sum_divisors_prime_pow
alias Qv:=List.pairwise_append
alias Qw:=Nat.mul_lt_mul_of_pos_right
alias Qx:=mul_nonneg
alias Qy:=mul_le_mul_of_nonneg_right
alias Qz:=pow_pos
alias Q0:=List.pairwise_cons
alias Q1:=List.mem_map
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
alias QD:=Nat.coprime_list_prod_right_iff
alias QE:=Finset.sum_insert
alias QF:=Nat.le_div_iff_mul_le
alias QG:=Finset.sort_nodup
alias QH:=Finset.mem_insert
alias QI:=dvd_mul_of_dvd_right
alias QJ:=Nat.mul_dvd_mul_left
alias QK:=Nat.dvd_of_mem_divisors
alias QL:=Finset.sum_sdiff
alias QM:=Nat.add_sub_of_le
alias QN:=List.singleton_append
alias QO:=Finset.sum_range_succ
alias QP:=Nat.le_add_right
alias QQ:=Nat.gcd_dvd_left
alias QR:=Nat.dvd_prime
alias QS:=Nat.le_log_of_pow_le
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
alias Zr:=Nat.sub_le_sub_right
alias Zs:=Nat.dvd_one
alias Zt:=Bool.and_eq_true_iff
alias Zu:=Nat.mul_div_cancel
alias Zv:=Nat.succ_le_of_lt
alias Zw:=List.pairwise_map
alias Zx:=Finset.mem_filter
alias Zy:=mul_dvd_mul_left
alias Zz:=List.all_eq_true
alias Z0:=Finset.mem_image
alias Z1:=Nat.dvd_sub
alias Z2:=Finset.union_subset
alias Z3:=mul_self_nonneg
alias Z4:=List.nodup_cons
alias Z5:=List.append_nil
alias Z6:=pow_nonneg
alias Z7:=div_nonneg
alias Z8:=Nat.add_assoc
alias Z9:=mul_lt_mul_of_pos_right
alias ZA:=Nat.pos_of_mul_pos_left
alias ZB:=max_eq_right
alias ZC:=lt_mul_of_one_lt_right
alias ZD:=dvd_pow_self
alias ZE:=Finset.mem_insert_self
alias ZF:=List.sum_map_mul_left
alias ZG:=zero_le_one
alias ZH:=max_eq_left
alias ZI:=le_trans
alias ZJ:=Nat.zero_le
alias ZK:=Finset.subset_insert
alias ZL:=sub_nonneg
alias ZM:=pow_add
alias ZN:=Nat.lt_succ_of_le
alias ZO:=Nat.lt_of_sub_pos
alias ZP:=lt_irrefl
alias ZQ:=Nat.le_of_not_gt
alias ZR:=Finset.mem_sdiff
alias ZS:=Finset.mem_erase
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
  have f1 : (0 : ℚ) < (p : ℚ) ^ e := Qz (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ f1 (Zc.mpr c4), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (c4 : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have f0 : (1 : ℚ) < p := by exact_mod_cast hp
  have r8 : (p : ℚ) ≤ q := by exact_mod_cast c4
  unfold limitingIndex
  rw [div_le_div_iff₀ (Zc.mpr (f0.trans_le r8)) (Zc.mpr f0)]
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
  exact Z7 (by positivity) (ZL.mpr f0.le)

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
  | cons x xs ih => exact Qx (index_nonneg _ _) ih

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
  | succ r ih => exact Qx (limitingIndex_nonneg hp) (ih (by omega))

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
    obtain ⟨g4, a3⟩ := Q0.mp g4
    refine ⟨hq, by omega, a9, a0, he, ih (by omega) ?_ ?_ a3⟩
    · intro z hz
      have b1 := g4 z hz
      have ft := (e2 z (Qh _ hz)).2.1
      obtain ⟨a, ha⟩ := a0
      obtain ⟨b, hb⟩ := ft
      change q < z.1 at b1
      omega
    · intro z hz
      exact e2 z (Qh _ hz)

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
    exact Qm (Qz (h x (by simp)).pos _)
      (ih (λ y hy ↦ h y (Qh _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, b1⟩ := hs
    obtain ⟨g4, a3⟩ := Q0.mp b1
    have f0 : ∀ y ∈ xs, Nat.Prime y.1 := λ y hy ↦ hp y (Qh _ hy)
    have i4 : (x.1 ^ x.2).Coprime (number xs) := by
      apply QD.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := Q1.mp hm
      exact Zl _ _ (hp x (by simp)) (f0 y hy) (g4 y hy).ne
    rw [number_cons, i4.sum_divisors_mul, ← ih ⟨f0, a3⟩,
      ← Qs, Zb (hp x (by simp))]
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
    · obtain ⟨y, hy, md⟩ := ih hm
      exact ⟨y, Qh _ hy, md⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (h9 : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs a8 ht ih =>
    obtain ⟨hp, o8⟩ := h9
    obtain ⟨g4, a3⟩ := Q0.mp o8
    obtain ⟨ma, kz⟩ := ih ⟨λ y hy ↦ hp y (Qh _ hy), a3⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, a8.2.1] using a8.1, ma⟩
    · simp only [List.map_cons, Q0]
      refine ⟨?_, kz⟩
      intro y hy
      obtain ⟨t, fz, rfl⟩ := Q1.mp hy
      obtain ⟨z, fu, fv⟩ := exists_fit_of_mem ht fz
      simpa only [Slot.minimum, a8.2.1, fv.2.1] using g4 z fu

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
  · exact Qz (by omega) _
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
  intro xs ys ⟨h9, p6, hylen⟩ b8 hw _
  have j0 :
      ((xs ++ ys).map λ x ↦ index x.1 x.2).prod ≤ b.upper := by
    rw [List.map_append, List.prod_append, Box.upper, ← hylen]
    have h := slot_prod_upper h9
    exact QY h (tail_prod_upper b9 p6) (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans h)
  rw [coordinate_index_eq, divisorSum_eq b8, ← Nat.abundancyIndex] at j0
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (j0.trans c2)

theorem close_of_upperNum_le {b : Box} (b9 : 1 < b.next)
    (c2 : b.upperNum ≤ 2 * b.upperDen) : b.Closed := by
  intro xs ys a1 b5 hw b0
  have k1 (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, a8⟩ := exists_fit_of_mem a1.1 hs
    rw [a8.2.1]
    exact a8.1.one_lt
  have s1 : 0 < b.upperDen := Qm (slot_den_pos k1) (tail_den_pos b9 _)
  have h : b.upper ≤ 2 := by
    rw [Box.upper, slot_upper_eq k1, tailUpper_eq b9, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (b.upperNum : ℚ) / (b.upperDen : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast s1)]
    exact_mod_cast c2
  exact close_of_upper_le_two b9 h xs ys a1 b5 hw b0

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨λ x hx ↦ h.1 x (QC _ hx), (Qv.mp h.2).1⟩

theorem close_at_nondeficient_minimum {b : Box}
    (c3 : 2 * number b.minimum ≤ divisorSum b.minimum)
    (z9     : ¬ (number b.minimum).Abundant ∨ (number b.minimum).Pseudoperfect ∨
      ∃ d ∈ (number b.minimum).properDivisors, ¬ d.Deficient) :
    b.Closed := by
  intro xs ys ⟨a8, _, _⟩ b8 hw hprimitive
  have c8 : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact Qp (minimum_dvd a8) _
  have g0 : PrimeCoordinates b.minimum := minimum_valid a8 (primeCoordinates_left b8)
  have b6 : ¬ (number b.minimum).Deficient :=
    λ h ↦ (deficient_iff_divisorSum_lt g0).mp h |>.not_ge c3
  obtain b1 | b2 := lt_or_eq_of_le (Qk hw.1.pos c8)
  · exact b6 (hprimitive _ (Nat.mem_properDivisors.mpr ⟨c8, b1⟩))
  · rw [b2] at z9
    rcases z9 with h | h | ⟨d, hd, h⟩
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
      have o8 := ih h.2
      refine .cons ?_ o8
      intro c hc
      rcases Q2.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((Q0.mp o8).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

theorem pseudoperfect_of_excess_list {n : ℕ} {ds : List ℕ}
    (hn : 0 < n) (e1 : ds.Nodup) (t5 : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (a5 : ∑ d ∈ n.divisors, d = 2 * n + ds.sum) : n.Pseudoperfect := by
  have f9 : ∑ d ∈ ds.toFinset, d = ds.sum := by
    clear a5 t5
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd, b6⟩ := Z4.mp e1
      have n5 : d ∉ ds.toFinset := by simpa using hd
      rw [List.toFinset_cons, QE n5, List.sum_cons, ih b6]
  have b4 : ds.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (t5 d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ ds.toFinset, sdiff_subset, ?_⟩
  have k2 := QL (f := λ d : ℕ ↦ d) b4
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at a5
  omega

theorem close_minimum_eq_two {b : Box}
    (h : divisorSum b.minimum = 2 * number b.minimum) : b.Closed := by
  intro xs ys a1 b8 hw b3
  have hv : PrimeCoordinates b.minimum := minimum_valid a1.1 (primeCoordinates_left b8)
  have hp : ¬ (number b.minimum).Abundant := by
    rw [Nat.abundant_iff_sum_divisors, ← divisorSum_eq hv, h]
    exact ZP _
  exact close_at_nondeficient_minimum h.ge (Or.inl hp) xs ys a1 b8 hw b3

theorem close_minimum_witness {b : Box} {ds : List ℕ}
    (e1 : ds.Nodup) (t5 : ∀ d ∈ ds, d ∣ number b.minimum ∧ d < number b.minimum)
    (a5 : divisorSum b.minimum = 2 * number b.minimum + ds.sum) : b.Closed := by
  intro xs ys a1 b8 hw b3
  have hv : PrimeCoordinates b.minimum := minimum_valid a1.1 (primeCoordinates_left b8)
  have c3 : 2 * number b.minimum ≤ divisorSum b.minimum := by omega
  have h : (number b.minimum).Pseudoperfect := pseudoperfect_of_excess_list
    (number_pos hv.1) e1 t5 (divisorSum_eq hv ▸ a5)
  exact close_at_nondeficient_minimum c3 (Or.inr (Or.inl h)) xs ys a1 b8 hw b3

theorem close_minimum_has_nondeficient_divisor {b : Box} {d : ℕ}
    (c3 : 2 * number b.minimum ≤ divisorSum b.minimum)
    (c8 : d ∣ number b.minimum) (k0 : d < number b.minimum) (hd : ¬ d.Deficient) :
    b.Closed :=
  close_at_nondeficient_minimum c3 (Or.inr (Or.inr
    ⟨d, Nat.mem_properDivisors.mpr ⟨c8, k0⟩, hd⟩))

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
  intro xs ys ⟨fb, ht, hr⟩ hp hw b0
  rcases forall₂_slot_split fb hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hw b0
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hw b0

theorem close_split_next {ss : List Slot} {p r : ℕ} (a0 : Odd p)
    (d0 : (⟨ss, p + 2, r + 1⟩ : Box).Closed)
    (e9 : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  intro xs ys ⟨hx, hy, c1⟩ b5 hw b0
  cases ys with
  | nil => simp at c1
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨c4, i6, hq, i9, he, ht⟩ := hy
    change p ≤ q at c4
    by_cases b2 : q = p
    · subst q
      have a8 : Slot.Fits ⟨p, 1, false⟩ (p, e) :=
        ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by
        simp [List.append_assoc]
      rw [eq] at b5 hw b0
      exact e9 hq (xs ++ [(p, e)]) ys
        ⟨Zn hx (.cons a8 .nil), ht, by simpa using c1⟩ b5 hw b0
    · have b1 : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := a0
        obtain ⟨b, hb⟩ := i9
        omega
      exact d0 xs ((q, e) :: ys) ⟨hx, ⟨b1, i6, hq, i9, he, ht⟩, c1⟩ b5 hw b0

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (t0 : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, a9, _, he, ht⟩ := h
    have f1 : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases y1 : ys = []
    · simpa [y1, number] using f1
    · exact f1.trans_le (Qn _ (ih ht y1).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (c3 : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨a8, a3, hylen⟩ b8 hw hprimitive
  have t0 : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have j7 := number_gt_one_of_tail a3 t0
  have h9 : 0 < number xs := number_pos (primeCoordinates_left b8).1
  have c8 := minimum_dvd a8
  have b1 : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Qk h9 c8).trans_lt (by
      simpa using (Qf j7 h9))
  have d3 : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact Qp c8 _, b1⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid a8 (primeCoordinates_left b8)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ d3) |>.not_ge c3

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
  have k8 (ls : Coordinates) :
      ls.Pairwise (λ x y ↦ x.1 < y.1) ↔ (ls.map Prod.fst).Pairwise (· < ·) :=
    Zw.symm
  rw [PrimeCoordinates, a9, k8, decrement_primes]
  exact ⟨(a9 xs).mp h.1, (k8 xs).mp h.2⟩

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
    (b1 : number (decrement b.minimum i) < number b.minimum)
    (az : 2 * number (decrement b.minimum i) ≤ divisorSum (decrement b.minimum i)) :
    b.Closed := by
  intro xs ys a8 b8 hw b0
  have hv : PrimeCoordinates b.minimum := minimum_valid a8.1 (primeCoordinates_left b8)
  have hd : ¬ (number (decrement b.minimum i)).Deficient :=
    λ h ↦ (deficient_iff_divisorSum_lt (decrement_coordinates hv i)).mp h |>.not_ge az
  exact close_minimum_has_nondeficient_divisor c3 (decrement_dvd b.minimum i)
    b1 hd xs ys a8 b8 hw b0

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
        obtain ⟨d0, e9⟩ := Zt.mp h
        have d9 : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := a0
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have f2 : 1 < p + 2 := by dsimp at a2; omega
        apply close_split_next a0 (ih f2 d9 d0)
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
        obtain ⟨d0, e9⟩ := Zt.mp h
        have d9 : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := a0
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have f2 : 1 < p + 2 := by dsimp at a2; omega
        apply close_split_next a0 (ih f2 d9 d0)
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
  simpa only [primeCoordinates, Zw] using n.primeFactors.sortedLT_sort.pairwise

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
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (QG _ _),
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
    (q0 : n.factorization 3 = 1) (bw : 5 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, 1) :: (5, n.factorization 5) :: xs ∧
      0 < n.factorization 5 ∧ ∀ x ∈ xs, 7 ≤ x.1 := by
  have hn : n ≠ 0 := by
    rcases a0 with ⟨k, hk⟩
    omega
  have h3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, q0]
    decide
  have h5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, bw, hn⟩
  have om : 5 ∈ n.primeFactors.erase 3 := ZS.mpr ⟨by decide, h5⟩
  let tail := (n.primeFactors.erase 3).erase 5
  have a3 (p : ℕ) (hp : p ∈ tail) : 7 ≤ p := by
    have ⟨mv, f0⟩ := ZS.mp hp
    have ⟨s8, ek⟩ := ZS.mp f0
    have pf := (Nat.prime_of_mem_primeFactors ek).one_lt
    obtain ⟨k, hk⟩ := a0.of_dvd_nat (Nat.dvd_of_mem_primeFactors ek)
    omega
  have df : ∀ p ∈ insert 5 tail, 3 ≤ p := by
    intro p hp
    rcases QH.mp hp with rfl | hp
    · decide
    · exact (by decide : 3 ≤ 7).trans (a3 p hp)
  have de : ∀ p ∈ tail, 5 ≤ p := λ p hp ↦ (by decide : 5 ≤ 7).trans (a3 p hp)
  have ep : 3 ∉ insert 5 tail := by
    intro h
    rcases QH.mp h with h | h
    · contradiction
    · have := a3 3 h
      omega
  have my : 5 ∉ tail := by
    intro h
    exact (ZS.mp h).1 rfl
  have kc : n.primeFactors = insert 3 (insert 5 tail) := by
    rw [show insert 5 tail = n.primeFactors.erase 3 from Finset.insert_erase om,
      Finset.insert_erase h3]
  refine ⟨tail.sort.map (λ p ↦ (p, n.factorization p)), ?_,
    Nat.Prime.factorization_pos_of_dvd (by decide) hn bw, ?_⟩
  · rw [primeCoordinates, kc, Finset.sort_insert (· ≤ ·) df ep,
      Finset.sort_insert (· ≤ ·) de my]
    simp [q0]
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Q1.mp hx
    exact a3 p ((Finset.mem_sort (· ≤ ·)).mp hp)

/-- The ordered prime coordinates of an odd multiple of three begin with
the exact valuation at three. -/
theorem primeCoordinates_three {n : ℕ} (a0 : Odd n) (q0 : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, q0, a0.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have a3 (p : ℕ) (f0 : p ∈ tail) : 5 ≤ p := by
    obtain ⟨t0, d3⟩ := ZS.mp f0
    have g0 := (Nat.prime_of_mem_primeFactors d3).one_lt
    obtain ⟨k, hk⟩ := a0.of_dvd_nat (Nat.dvd_of_mem_primeFactors d3)
    omega
  have a2 : ∀ p ∈ tail, 3 ≤ p := λ p f0 ↦ (show 3 ≤ 5 by decide).trans (a3 p f0)
  have ep : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (λ p ↦ (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) a2 ep]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Q1.mp hx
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
  intro xs ys ⟨hf, ht, hy⟩ b5 b1 hw _
  have fx : 0 < number xs := number_pos (primeCoordinates_left b5).1
  have hx : number b.minimum ≤ number xs := Qk fx (minimum_dvd hf)
  have s4 := tailMinimum_le_number ht
  rw [hy] at s4
  rw [number_append] at b1
  exact b1.not_ge (hB.trans (Qj hx s4))

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  λ xs ys hm hv _ hw hp ↦ h xs ys hm hv hw hp

/-- A root with no fixed coordinates covers every odd integer of the given
support, and the lower product bound rules out sufficiently long supports. -/
theorem noPrimitiveWeirdBelow_of_roots {B k : ℕ}
    (a7 : B ≤ tailMinimum 3 (k + 1))
    (ea : ∀ r ≤ k, (⟨[], 3, r⟩ : Box).ClosedBelow B)
    {n : ℕ} (hn : n < B) (ho : Odd n) (hw : n.Weird)
    (b3 : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  obtain ⟨ys, g4, a9, _, j0, _⟩ := exists_primeCoordinates ho.pos.ne'
  have e2 (x : ℕ × ℕ) (hx : x ∈ ys) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 :=
    ⟨(a9 x hx).1, (a9 x hx).2.2 ho, (a9 x hx).2.1⟩
  have ht : TailFits 3 ys := by
    apply tailFits_of_sorted (by decide : 2 < 3) _ e2 g4
    intro x hx
    have hp := ((e2 x hx).1.one_lt)
    obtain ⟨a, ha⟩ := (e2 x hx).2.1
    omega
  have b2 : number ys = n := j0
  have r9      : ys.length ≤ k := by
    by_contra! hl
    have t2    : ∀ s t : ℕ, s ≤ t → ∀ p : ℕ, 0 < p →
        tailMinimum p s ≤ tailMinimum p t := by
      intro s t h
      induction h with
      | refl => intros; rfl
      | @step t h ih =>
        intro p hp
        exact (ih p hp).trans (by
          rw [tailMinimum]
          exact (tailMinimum_mono (show p ≤ p + 2 by omega) t).trans
            (Qr _ hp))
    have hh := a7.trans ((t2 _ _ (by omega) 3 (by decide)).trans
      (tailMinimum_le_number ht))
    omega
  exact ea ys.length r9 [] ys ⟨.nil, ht, rfl⟩
    ⟨λ x hx ↦ (a9 x hx).1, g4⟩ (b2.symm ▸ hn)
    (b2.symm ▸ hw) (b2.symm ▸ b3)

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
  intro xs ys ⟨fb, ht, hr⟩ hp b1 hw b0
  rcases forall₂_slot_split fb hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp b1 hw b0
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp b1 hw b0

theorem closeBelow_split_next {ss : List Slot} {B p r : ℕ} (a0 : Odd p)
    (d0 : (⟨ss, p + 2, r + 1⟩ : Box).ClosedBelow B)
    (e9 : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, c1⟩ b5 b1 hw b0
  cases ys with
  | nil => simp at c1
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨c4, i6, hq, i9, he, ht⟩ := hy
    change p ≤ q at c4
    by_cases b2 : q = p
    · subst q
      have a8 : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at b5 b1 hw b0
      exact e9 hq (xs ++ [(p, e)]) ys
        ⟨Zn hx (.cons a8 .nil), ht, by simpa using c1⟩ b5 b1 hw b0
    · have gk : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := a0
        obtain ⟨b, hb⟩ := i9
        omega
      exact d0 xs ((q, e) :: ys) ⟨hx, ⟨gk, i6, hq, i9, he, ht⟩, c1⟩
        b5 b1 hw b0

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
        obtain ⟨d0, e9⟩ := Zt.mp h
        have d9 : Odd (p + 2) := by
          obtain ⟨k, hk⟩ := a0
          exact ⟨k + 1, by dsimp at hk; omega⟩
        have f2 : 1 < p + 2 := by dsimp at a2; omega
        apply closeBelow_split_next a0 (ih f2 d9 d0)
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
    obtain ⟨a2, j9, a9, a0, he, ht⟩ := h
    exact ⟨hp.trans a2, j9, a9, a0, he, ht⟩

theorem tailFits_gap {p q : ℕ} {xs : Coordinates} (h : gapOk p q = true) (ht : TailFits p xs) :
    TailFits q xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨a2, j9, a9, a0, he, hx⟩ := ht
    have hq : q ≤ r := ZQ λ b1 ↦ no_prime_of_gapOk h a2 b1 a9
    exact ⟨hq, j9, a9, a0, he, hx⟩

theorem rankFloor_of_steps {p : ℕ} {ps : List ℕ} {xs : Coordinates}
    (u1 : floorSteps (p :: ps) = true) (ht : TailFits p xs) : RankFloor (p :: ps) xs := by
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
      obtain ⟨hg, b9⟩ := Zt.mp u1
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
        (ih ht (by simpa using c1) (λ y hy ↦ hp y (Qh _ hy)))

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
  obtain ⟨xs, g4, b5, _, j0, _⟩ := exists_primeCoordinates ho.pos.ne'
  have e4 : number xs = n := j0
  have ht : TailFits 7 xs := by
    apply tailFits_of_sorted (by decide : 2 < 7) _ _ g4
    · intro x hx
      have a9 := (b5 x hx).1
      have mw := (b5 x hx).2.2 ho
      have hd : x.1 ∣ n := by
        have f1 : x.1 ^ x.2 ∣ number xs := by
          apply List.dvd_prod (Q1.mpr ⟨x, hx, rfl⟩)
        have he := (b5 x hx).2.1
        exact (ZD _ he.ne').trans (e4 ▸ f1)
      have h3 : x.1 ≠ 3 := λ eq ↦ h.1 (eq ▸ hd)
      have h5 : x.1 ≠ 5 := λ eq ↦ h.2 (eq ▸ hd)
      have hp := a9.one_lt
      obtain ⟨k, hk⟩ := mw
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
  have au : (roughFloors.map limitingIndex).prod < 2 := by decide +kernel
  rw [coordinate_index_eq, divisorSum_eq ⟨λ x hx ↦ (b5 x hx).1, g4⟩,
    e4, ← Nat.abundancyIndex] at c2
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp ha).not_ge (c2.trans au.le)

theorem support_lt_of_floor_product {p B n : ℕ} {ps : List ℕ}
    (hn : n < B) (ho : Odd n) (hp : 2 < p)
    (v4 : ∀ q ∈ n.primeFactors, p ≤ q)
    (u1 : floorSteps (p :: ps) = true)
    (j0 : B ≤ (p :: ps).prod) :
    n.primeFactors.card < (p :: ps).length := by
  let xs := primeCoordinates n
  have e2 (x : ℕ × ℕ) (hx : x ∈ xs) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have h := primeCoordinates_prime_pos hx
    exact ⟨h.1, primeCoordinates_odd ho hx, h.2⟩
  have ht : TailFits p xs := by
    apply tailFits_of_sorted hp _ e2 (primeCoordinates_pairwise n)
    intro x hx
    obtain ⟨q, e⟩ := x
    exact v4 q (mem_primeCoordinates.mp hx).1
  have hr := rankFloor_of_steps u1 ht
  have c1 : xs.length = n.primeFactors.card := primeCoordinates_length n
  have b2 : number xs = n := primeCoordinates_prod ho.pos.ne'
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
  have pr : n.primeFactors.card < 17 := by simpa [floorTo61, roughFloors] using h
  omega

theorem coprimeThreeOddBelow10Pow21_primeFactors_card_le_fifteen {n : ℕ}
    (hn : n < 10 ^ 21) (ho : Odd n) (h3 : ¬ 3 ∣ n) : n.primeFactors.card ≤ 15 := by
  have hf (q : ℕ) (hq : q ∈ n.primeFactors) : 5 ≤ q := by
    have a9 := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨k, hk⟩ := ho.of_dvd_nat hd
    have g0 := a9.one_lt
    have kb : q ≠ 3 := λ b2 ↦ h3 (b2 ▸ hd)
    omega
  have h := support_lt_of_floor_product (ps := roughFloors ++ [61]) hn ho (by decide) hf
    (by decide +kernel) (by decide +kernel)
  have pt : n.primeFactors.card < 16 := by simpa [roughFloors] using h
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
    have hp : p ≠ 3 := λ b2 ↦ h3 (b2 ▸ hd)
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
  have b1 : ([5, 7, 11, 13, 17, 19].map limitingIndex).prod < 2 := by decide +kernel
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp ha).not_ge (h.trans b1.le)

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
    have hp : p ≠ 3 := λ b2 ↦ h3 (b2 ▸ hd)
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
  have hk := ZA hn
  let scale : ℕ ↪ ℕ := ⟨(· * k), λ _ _ h ↦ Nat.eq_of_mul_eq_mul_right hk h⟩
  refine ⟨hn, s.map scale, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨oe, ki⟩ := Nat.mem_properDivisors.mp (b4 ha)
    exact Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right oe k, Qw ki hk⟩
  · rw [sum_map]
    change (∑ a ∈ s, a * k) = d * k
    rw [← sum_mul, a5]

/-- Choose the least nondeficient divisor. A perfect divisor already gives a
pseudoperfect representation, so the selected divisor is weird and primitive.
The relation `d ∣ n` lets callers transfer their own restrictions. -/
theorem primitiveWeirdDivisor {n : ℕ} (hw : n.Weird) :
    ∃ d : ℕ, d ∣ n ∧ d.Weird ∧ ∀ k ∈ d.properDivisors, k.Deficient := by
  have x1 : ∃ d : ℕ, d ∣ n ∧ ¬ d.Deficient :=
    ⟨n, dvd_rfl, λ h ↦ (not_lt_of_gt hw.1) h⟩
  let d := Nat.find x1
  have hd : d ∣ n := (Nat.find_spec x1).1
  have b6 : ¬ d.Deficient := (Nat.find_spec x1).2
  have j9 : 0 < d := Zo hd hw.1.pos
  have bt : ¬ d.Pseudoperfect := λ hp ↦ hw.2 (pseudoperfectOfDvd hw.1.pos hd hp)
  refine ⟨d, hd, ⟨?_, bt⟩, ?_⟩
  · by_contra mx
    exact bt (((Nat.perfect_iff_not_abundant_and_not_deficient j9.ne).2
      ⟨mx, b6⟩).pseudoperfect)
  · intro k hk
    obtain ⟨nd, b1⟩ := Nat.mem_properDivisors.mp hk
    by_contra! gv
    exact (not_le_of_gt b1) (Nat.find_min' x1 ⟨nd.trans hd, gv⟩)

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
  obtain ⟨d, hd, o9, b3⟩ := primitiveWeirdDivisor hw
  have j4 := Finset.card_le_card (Nat.primeFactors_mono hd hw.1.pos.ne')
  exact o9.2 (verify d (ho.of_dvd_nat hd) o9.1 (by omega) b3)

/-- The strict cutoff also passes to the primitive divisor. -/
theorem noOddWeirdBelowOfPrimitive {B : ℕ}
    (verify : ∀ m < B, Odd m → m.Abundant →
      (∀ d ∈ m.properDivisors, d.Deficient) → m.Pseudoperfect) :
    ∀ n < B, Odd n → ¬ n.Weird := by
  intro n hn ho hw
  obtain ⟨d, hd, o9, b3⟩ := primitiveWeirdDivisor hw
  have b1 := (Qk hw.1.pos hd).trans_lt hn
  exact o9.2 (verify d b1 (ho.of_dvd_nat hd) o9.1 b3)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- Start sorted coordinates at a known least prime divisor. -/
theorem primeCoordinates_start {n p : ℕ} (hm : p ∈ n.primeFactors)
    (hp : ∀ q ∈ n.primeFactors, p ≤ q) :
    ∃ xs, primeCoordinates n = (p, n.factorization p) :: xs := by
  let rest := n.primeFactors.erase p
  have a2 : ∀ q ∈ rest, p ≤ q := λ q hq ↦ hp q (ZS.mp hq).2
  have e5 : p ∉ rest := Finset.notMem_erase _ _
  refine ⟨rest.sort.map (λ q ↦ (q, n.factorization q)), ?_⟩
  rw [primeCoordinates, ← Finset.insert_erase hm, Finset.sort_insert (· ≤ ·) a2 e5]
  rfl

theorem fangRoots_cover {n : ℕ} (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant) :
    ∃ p a ys, (p = 3 ∨ p = 5) ∧
      primeCoordinates n = [(p, a)] ++ ys ∧
      Slot.Fits ⟨p, 1, false⟩ (p, a) ∧ TailFits (p + 2) ys ∧
      ys.length + 1 = n.primeFactors.card := by
  have oo := smallOddAbundant_has_three_or_five hn ho ha
  let p := if 3 ∣ n then 3 else 5
  have hp : p = 3 ∨ p = 5 := by unfold p; split <;> simp
  have a9 : p.Prime := by
    rcases hp with h | h <;> rw [h] <;> decide
  have hd : p ∣ n := by
    unfold p
    split <;> rename_i h
    · exact h
    · exact oo.resolve_left h
  have hm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨a9, hd, ho.pos.ne'⟩
  have eu (q : ℕ) (hq : q ∈ n.primeFactors) : p ≤ q := by
    have cr := Nat.prime_of_mem_primeFactors hq
    have bl := Nat.dvd_of_mem_primeFactors hq
    have g0 := cr.one_lt
    obtain ⟨i, hi⟩ := ho.of_dvd_nat bl
    unfold p
    split <;> rename_i h
    · omega
    · have t0 : q ≠ 3 := λ he ↦ h (he ▸ bl)
      omega
  obtain ⟨ys, b2⟩ := primeCoordinates_start hm eu
  let a := n.factorization p
  have c1 : ys.length + 1 = n.primeFactors.card := by
    have h := primeCoordinates_length n
    rw [b2, List.length_cons] at h
    exact h
  have o8 := primeCoordinates_pairwise n
  rw [b2, Q0] at o8
  have hx (x : ℕ × ℕ) (hx : x ∈ ys) : x ∈ primeCoordinates n := by
    rw [b2]
    exact Qh _ hx
  have n4 : Odd p := ho.of_dvd_nat hd
  have a3 : TailFits (p + 2) ys := by
    apply tailFits_of_sorted (by omega : 2 < p + 2) _ _ o8.2
    · intro x h
      have hq := o8.1 x h
      obtain ⟨i, hi⟩ := n4
      obtain ⟨j, hj⟩ := primeCoordinates_odd ho (hx x h)
      change p < x.1 at hq
      omega
    · intro x h
      have h' := primeCoordinates_prime_pos (hx x h)
      exact ⟨h'.1, primeCoordinates_odd ho (hx x h), h'.2⟩
  exact ⟨p, a, ys, hp, b2, ⟨a9, rfl,
    a9.factorization_pos_of_dvd ho.pos.ne' hd, by simp⟩, a3, c1⟩

/-- A bounded root at five discharges its matching support and exponent range. -/
theorem noPrimitiveWeird10Pow21_coprimeThree_of_exponentRoot {n r e : ℕ} {fixed : Bool}
    (root : (⟨[⟨5, e, fixed⟩], 7, r⟩ : Box).ClosedBelow (10 ^ 21))
    (hn : n < 10 ^ 21) (ho : Odd n) (h3 : ¬ 3 ∣ n)
    (hc : n.primeFactors.card = r + 1)
    (b3 : ∀ d ∈ n.properDivisors, d.Deficient)
    (a2 : e ≤ n.factorization 5) (h8 : fixed = true → e = n.factorization 5) :
    ¬ n.Weird := by
  intro hw
  obtain ⟨p, a, ys, hp, b2, a8, ht, c1⟩ := fangRoots_cover hn ho hw.1
  have ia : ys.length = r := by omega
  have mv : p = 5 := by
    rcases hp with rfl | h
    · have hm : (3, a) ∈ primeCoordinates n := by rw [b2]; simp
      exact (h3 (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hm).1)).elim
    · exact h
  subst p
  have g7 : number ([(5, a)] ++ ys) = n := by
    rw [← b2]
    exact primeCoordinates_prod ho.pos.ne'
  have d2 : PrimeCoordinates ([(5, a)] ++ ys) := by
    rw [← b2]
    exact ⟨λ x hx ↦ (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  have kd := (mem_primeCoordinates.mp (show (5, a) ∈ primeCoordinates n by rw [b2]; simp)).2
  have ik : Slot.Fits ⟨5, e, fixed⟩ (5, a) := by
    rw [kd]
    exact ⟨(by decide : (5 : ℕ).Prime), rfl, a2, h8⟩
  exact root [(5, a)] ys ⟨.cons ik .nil, ht, ia⟩ d2
    (g7.symm ▸ hn) (g7.symm ▸ hw) (g7.symm ▸ b3)

/-- A bounded root at five discharges the matching support coprime to three. -/
theorem noPrimitiveWeird10Pow21_coprimeThree_of_root {n r : ℕ}
    (root : (⟨[⟨5, 1, false⟩], 7, r⟩ : Box).ClosedBelow (10 ^ 21))
    (hn : n < 10 ^ 21) (ho : Odd n) (h3 : ¬ 3 ∣ n)
    (hc : n.primeFactors.card = r + 1)
    (b3 : ∀ d ∈ n.properDivisors, d.Deficient) : ¬ n.Weird := by
  intro hw
  have ja := (smallOddAbundant_has_three_or_five hn ho hw.1).resolve_left h3
  have a2 := (by decide : (5 : ℕ).Prime).factorization_pos_of_dvd ho.pos.ne' ja
  exact noPrimitiveWeird10Pow21_coprimeThree_of_exponentRoot root hn ho h3 hc b3 a2
    (by simp) hw

/-- Fang's two starting primes and the support window after proving the first
variant suffice for the bounded exclusion. -/
theorem noOddWeird10Pow21_of_support_and_fangRoots
    (h6 : ∀ n : ℕ, Odd n → n.Weird → 6 ≤ n.primeFactors.card)
    (h3 : ∀ r, 5 ≤ r → r ≤ 15 → (⟨[⟨3, 1, false⟩], 5, r⟩ : Box).ClosedBelow (10 ^ 21))
    (h5 : ∀ r, 6 ≤ r → r ≤ 14 → (⟨[⟨5, 1, false⟩], 7, r⟩ : Box).ClosedBelow (10 ^ 21)) :
    ∀ n < 10 ^ 21, Odd n → ¬ n.Weird := by
  intro n hn ho hw
  obtain ⟨d, v5, o9, b3⟩ := primitiveWeirdDivisor hw
  have k0 : d < 10 ^ 21 := (Qk hw.1.pos v5).trans_lt hn
  have n1 : Odd d := ho.of_dvd_nat v5
  obtain ⟨p, a, ys, hp, b2, a8, ht, c1⟩ := fangRoots_cover k0 n1 o9.1
  have d5 := h6 d n1 o9
  have gi : 5 ≤ ys.length := by omega
  have g7 : number ([(p, a)] ++ ys) = d := by
    rw [← b2]
    exact primeCoordinates_prod n1.pos.ne'
  have b5 : PrimeCoordinates ([(p, a)] ++ ys) := by
    rw [← b2]
    exact ⟨λ x hx ↦ (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise d⟩
  have hc : (⟨[⟨p, 1, false⟩], p + 2, ys.length⟩ : Box).ClosedBelow (10 ^ 21) := by
    rcases hp with rfl | rfl
    · have f7 := oddBelow10Pow21_primeFactors_card_le_sixteen k0 n1
      exact h3 ys.length gi (by omega)
    · have bu : ¬ 3 ∣ d := by
        intro h3
        obtain ⟨zs, hz, _⟩ := primeCoordinates_three n1 h3
        rw [hz] at b2
        simp at b2
      have f7 := coprimeThreeOddBelow10Pow21_primeFactors_card_le_fifteen k0 n1 bu
      have a2 := coprimeThree_oddAbundant_primeFactors_card_ge_seven n1 o9.1 bu
      exact h5 ys.length (by omega) (by omega)
  exact hc [(p, a)] ys ⟨.cons a8 .nil, ht, rfl⟩ b5
    (g7.symm ▸ k0) (g7.symm ▸ o9) (g7.symm ▸ b3)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

/-- Multiplication by a new prime gives an affine equation for the excess over twice the number. -/
theorem squarefreeExcess {m q s : ℕ} (hq : q.Prime) (d4 : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (c0 : s ≤ 2 * m) :
    (∑ d ∈ (m * q).divisors, d) + (2 * m - s) * q = 2 * (m * q) + s := by
  have hc : m.Coprime q := (hq.coprime_iff_not_dvd.mpr d4).symm
  have gj : (∑ d ∈ q.divisors, d) = 1 + q := by
    rw [hq.divisors]
    simp [hq.ne_one.symm]
  have kj := congrArg (· * q) (Qd c0)
  rw [Nat.add_mul, Nat.mul_assoc] at kj
  rw [hc.sum_divisors_mul, hs, gj, Nat.mul_add, Nat.mul_one]
  omega

/-- A core subset sum may be extended by one multiple of the new prime to
represent the excess of the squarefree extension. -/
theorem squarefreePseudoperfectOfSubset {m q s h : ℕ} (hq : q.Prime) (d4 : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (c0 : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) {t : Finset ℕ} (ht : t ⊆ m.divisors)
    (fy : (∑ d ∈ t, d) + (2 * m - s + h) * q = s) :
    (m * q).Pseudoperfect := by
  have hm : 0 < m := Nat.pos_of_ne_zero (λ hm ↦ d4 (hm ▸ dvd_zero q))
  have mz : 0 < m * q := Qm hm hq.pos
  have gz : m < m * q := by simpa using Qf hq.one_lt hm
  have b2 := squarefreeExcess hq d4 hs c0
  rw [Nat.add_mul] at fy
  have b7    : t ⊆ (m * q).properDivisors := by
    intro d hd
    have c8 := (Zg.mp (ht hd)).1
    exact Nat.mem_properDivisors.mpr
      ⟨c8.trans   (Qg m q),
        (Qk hm c8).trans_lt gz⟩
  suffices x1 : ∃ u ⊆ (m * q).properDivisors, ∑ d ∈ u, d = (∑ d ∈ t, d) + h * q by
    obtain ⟨u, hu, dr⟩ := x1
    refine ⟨mz, (m * q).properDivisors \ u, Finset.sdiff_subset, ?_⟩
    have hc := QL (f := λ d : ℕ ↦ d) hu
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at b2
    omega
  rcases hh with rfl | hh
  · exact ⟨t, b7, by simp⟩
  · obtain ⟨f3, b1⟩ := Nat.mem_properDivisors.mp hh
    have d3 : h * q ∈ (m * q).properDivisors := Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right f3 q, Qw b1 hq.pos⟩
    have e5 : h * q ∉ t := λ s6 ↦
      d4 ((QV q h).trans (Zg.mp (ht s6)).1)
    refine ⟨insert (h * q) t, Zm d3 b7, ?_⟩
    rw [QE e5, QA]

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
    (mb : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := a4 x ha hx
    exact ⟨t, ht.trans (ZK v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := a4 (x - v) (by omega) (by omega)
    refine ⟨insert v t, QX _ ht, ?_⟩
    rw [QE (λ h ↦ hv (ht h)), hs]
    omega

/-- Complementing within the divisor set reflects an interval of covered sums. -/
theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (a4 : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (o0 : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x d5 ig
  obtain ⟨t, ht, hs⟩ := a4 ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have p9 := QL (f := λ d : ℕ ↦ d) ht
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
    have e5 : m ∉ t := λ h ↦ (ZP m) (Nat.mem_properDivisors.mp (ht h)).2
    refine ⟨insert m t, Zm (Zg.mpr ⟨dvd_rfl, hm⟩) b7, ?_⟩
    rw [QE e5, a5]
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- A jump covers every possible head prime in the skipped interval. -/
theorem close_jump_next {ss : List Slot} {p stop r : ℕ}
    (d0 : (⟨ss, stop, r + 1⟩ : Box).Closed)
    (e9    : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  intro xs ys ⟨hx, hy, c1⟩ b5 hw b0
  cases ys with
  | nil => simp at c1
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨c4, i6, hq, i9, he, ht⟩ := hy
    by_cases q6 : q < stop
    · have a8 : Slot.Fits ⟨q, 1, false⟩ (q, e) :=
        ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at b5 hw b0
      exact e9 q c4 q6 hq i9 (xs ++ [(q, e)]) ys
        ⟨Zn hx (.cons a8 .nil), ht, by simpa using c1⟩ b5 hw b0
    · exact d0 xs ((q, e) :: ys)
        ⟨hx, ⟨ZQ q6, i6, hq, i9, he, ht⟩, c1⟩ b5 hw b0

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
    obtain ⟨x, xs, hx, h9, rfl⟩ := h
    obtain ⟨as, y, rfl, ht, hy⟩ := ih h9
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
  intro xs ys a1 b8 hw b0
  have i3 : PrimeCoordinates box.minimum :=
    minimum_valid a1.1 (primeCoordinates_left b8)
  have d2 : box.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [box, Box.minimum, Slot.minimum]
  rw [d2] at i3
  have hq : q.Prime := i3.1 (q, 1) (by simp)
  have gl : q.Coprime m := by
    rw [← hm]
    apply QD.mpr
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Q1.mp hw
    have bg := (Qv.mp i3.2).2.2 y hy (q, 1) (by simp)
    rw [← pow_one q]
    exact Zl _ _ hq (i3.1 y (QC _ hy)) (Ne.symm bg.ne)
  have a5 : ∑ d ∈ m.divisors, d = s := by
    rw [← hm, ← divisorSum_eq (primeCoordinates_left i3), hs]
  have e5 : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp gl
  have z8 : (m * q).Pseudoperfect := squarefreePseudoperfectOfProperInterval hq e5
    a5 c0 (hh.imp_right Nat.mem_properDivisors.mpr) hc a4 a2 f7
  have hn : number box.minimum = m * q := by
    rw [d2, number_append, hm]
    simp [number]
  have hd : 2 * number box.minimum ≤ divisorSum box.minimum := by
    rw [divisorSum_eq (d2.symm ▸ i3), hn]
    have he := squarefreeExcess hq e5 a5 c0
    omega
  exact close_at_nondeficient_minimum hd (Or.inr (Or.inl (hn.symm ▸ z8)))
    xs ys a1 b8 hw b0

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
  intro q i6 k4 hp ho
  by_cases h : q < mid
  · exact h₁ q i6 h hp ho
  · exact h₂ q (ZQ h) k4 hp ho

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
  have fj := h (q - lo) (Za.mpr (by omega))
  rw [show lo + (q - lo) = q by omega] at fj
  exact (fj hp.minFac_eq).elim

theorem headRange_squarefree {ss : List Slot} {m s h a b c lo hi : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (c0 : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (a4 : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (d5 : s ≤ b + c + (2 * m - s + h) * lo)
    (ig : a + c + (2 * m - s + h) * (hi - 1) ≤ s) :
    HeadRangeClosed ss 0 lo hi := by
  intro q i6 k4 _ _
  have hu : q ≤ hi - 1 := by omega
  have ha := Qb (2 * m - s + h) hu
  have hb := Qb (2 * m - s + h) i6
  have cb := Qc q (show 2 * m - s ≤ 2 * m - s + h by omega)
  exact close_squarefree_interval hm hs c0 hh hc a4 (by omega) (by omega) (by omega)

theorem headRange_nondeficient_prefix {ss : List Slot} {r lo hi m s : ℕ}
    (hr : 0 < r) (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (e8 : (2 * m - s) * (hi - 1) ≤ s) :
    HeadRangeClosed ss r lo hi := by
  intro q _ k4 _ _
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
      have ex : i < xs.length := by simpa using hi
      simp [decrement, ih ex]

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
    (ex : i < ss.length)
    (hz : number (decrement (ss.map Slot.minimum) i) = z)
    (ht : divisorSum (decrement (ss.map Slot.minimum) i) = t)
    (jw : z < number (ss.map Slot.minimum))
    (e8 : (2 * z - t) * (hi - 1) ≤ t) :
    HeadRangeClosed ss r lo hi := by
  intro q _ k4 hq _
  let b : Box := ⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩
  intro xs ys a8 b5 hw b0
  have hv : PrimeCoordinates b.minimum :=
    minimum_valid a8.1 (primeCoordinates_left b5)
  have i3 : b.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [b, Box.minimum, Slot.minimum]
  have it : 2 * (z * q) ≤ t * (1 + q) := by
    have bn : q ≤ hi - 1 := by omega
    have h₁ := (Qb (2 * z - t) bn).trans e8
    have h₂ := Qc q (show 2 * z ≤ 2 * z - t + t by omega)
    rw [Nat.add_mul] at h₂
    rw [← Nat.mul_assoc, Nat.mul_add] 
    simp only [Nat.mul_one]
    omega
  have v6 : decrement b.minimum i = decrement (ss.map Slot.minimum) i ++ [(q, 1)] := by
    rw [i3, decrement_append_left (by simpa using ex)]
  have v5 : number (decrement b.minimum i) = z * q := by
    rw [v6, number_append, hz]
    simp [number]
  have f9 : divisorSum (decrement b.minimum i) = t * (1 + q) := by
    rw [v6, divisorSum_append, ht]
    simp [divisorSum, powerSum]
  have kg : ¬ (number (decrement b.minimum i)).Deficient := by
    rw [deficient_iff_divisorSum_lt (decrement_coordinates hv i), v5, f9]
    exact it.not_gt
  have io : number (decrement b.minimum i) < number b.minimum := by
    rw [v5, show number b.minimum = _ from product_after_head ss q]
    exact Qw jw hq.pos
  have m6 : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact Qp (minimum_dvd a8.1) _
  have c8 := (decrement_dvd b.minimum i).trans m6
  have b1 := io.trans_le (Qk hw.1.pos m6)
  exact kg (b0 _ (Nat.mem_properDivisors.mpr ⟨c8, b1⟩))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- A jump at a fixed size cutoff closes the skipped heads and the continuation. -/
theorem closeBelow_jump_next {ss : List Slot} {B p stop r : ℕ}
    (d0 : (⟨ss, stop, r + 1⟩ : Box).ClosedBelow B)
    (e9    : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, c1⟩ b5 a7 hw b0
  cases ys with
  | nil => simp at c1
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨c4, i6, hq, i9, he, ht⟩ := hy
    by_cases q6 : q < stop
    · have a8 : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have i2 : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [i2] at b5 a7 hw b0
      exact e9 q c4 q6 hq i9 (xs ++ [(q, e)]) ys
        ⟨Zn hx (.cons a8 .nil), ht, by simpa using c1⟩ b5 a7 hw b0
    · exact d0 xs ((q, e) :: ys)
        ⟨hx, ⟨ZQ q6, i6, hq, i9, he, ht⟩, c1⟩ b5 a7 hw b0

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
  have x6 : stop ≤ number ys :=
    (Qn stop (tailMinimum_pos_of_pos (stop + 2) r (by omega))).trans a3
  rw [number_append]
  exact Qj e3 x6

/-- A finite head range closes the box below `B` once the slot minimum
times the first unchecked head reaches `B`. Taking `r = 0` gives the
last-prime cutoff. -/
theorem closeBelow_of_headRange_size_stop {ss : List Slot} {B p stop r : ℕ}
    (ec : HeadRangeClosed ss r p stop)
    (a7 : B ≤ number (ss.map Slot.minimum) * stop) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  apply closeBelow_jump_next (stop := stop)
  · intro xs ys a1 b5 b1 _ _
    exact b1.not_ge (a7.trans (minimum_mul_head_le_of_matches a1 b5))
  · intro q i6 k4 hq a0
    exact closedBelow_of_closed (ec q i6 k4 hq a0) B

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
      have b1 : d < n := by
        have h₂ := Qc d hd
        omega
      have i7 : n % d ≠ 0 := by
        intro i7
        rcases (QR hp).mp (Nat.dvd_of_mod_eq_zero i7) with h₁ | hn
        · omega
        · omega
      exact (if_neg i7).trans (ih (d + 2) (by omega))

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
    · exact (QP _ _).trans (ih _)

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
      have kb : p ≠ q := by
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
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (QP _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨a2, _, a9, a0, _, o7⟩ := ht
      have i5 := firstAllowedOdd_le_prime hp a0 a9 a2 32
      have d9 : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨i5, ih d9 (tailFits_weaken (by omega) o7)⟩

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
  intro xs ys ⟨hf, ht, hy⟩ b5 b1 _ _
  have hx := Qk (number_pos (primeCoordinates_left b5).1) (minimum_dvd hf)
  have s4 := tailPrimeFloor_product_le a0 ht hy.ge
  rw [number_append] at b1
  exact b1.not_ge (hB.trans (Qj hx s4))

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
  have k1 (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem e3 hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have s1 : 0 < rankedUpperDen b := Qm (slot_den_pos k1) (ranked_floor_den_pos hp)
  have m5 : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq k1, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast s1)]
    exact_mod_cast c2
  have au := floorIndex_upper (tailPrimeFloor_correct a0 a3 b.remaining)
    (by simpa only [tailPrimeFloor_length] using c1.le) hp
  have d7 : ((xs ++ ys).map (λ x ↦ index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (QY (slot_prod_upper e3) au (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper e3))).trans m5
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
  have d3 := List.find?_some h
  have n6 := List.mem_of_find?_eq_some h
  obtain ⟨j, _, k1⟩ := List.mem_filterMap.mp n6
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp k1
  cases he
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at d3
  exact closeBelow_fix_slot_of_size hu d3.1 a0 d3.2 e7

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
  have s9 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold index
  rw [a5, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, pow_succ',
    mul_div_mul_left _ _ s9]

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
    have jk : (0 : ℚ) < p := by exact_mod_cast hp
    have jz : (p : ℚ) ≤ q := by exact_mod_cast c4
    exact add_le_add ih (one_div_le_one_div_of_le (Qz jk _)
      (pow_le_pow_left₀ jk.le jz _))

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
  obtain ⟨hp, hq, he, h8⟩ := hx
  exact ⟨hq ▸ hp.one_lt, hq.le, he, h8⟩

private theorem numericalFit_of_rankFloor {ps : List ℕ} {xs : Coordinates} {p : ℕ}
    (hr : RankFloor ps xs) (hl : ps.length = xs.length)
    (bo : ∀ q ∈ ps, 1 < q) (ht : TailFits p xs) :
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
      obtain ⟨_, _, _, _, he, o7⟩ := ht
      exact .cons ⟨bo q (by simp), d7, he, by simp [floorSlot]⟩
        (ih a3 (by simpa using hl) (λ q' bn ↦ bo q' (Qh _ bn)) o7)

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
    exact ⟨Qm (Qz (Q7.trans hx.1) _) ih.1,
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
    have z5 : number xs < number (ss.map Slot.minimum) * (R + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := s.prime ^ s.exponent)
      rw [← Nat.mul_assoc]
      exact (Qc _ (numericalFit_pow_le hx)).trans_lt a7
    have k6     : s.prime ^ (x.2 - s.exponent) ≤ R := by
      by_contra! hh
      have e6   : (s.prime ^ s.exponent * number (ss.map Slot.minimum)) *
          s.prime ^ (x.2 - s.exponent) ≤ x.1 ^ x.2 * number xs := by
        calc
          _ = s.prime ^ x.2 * number (ss.map Slot.minimum) := by
            rw [mul_right_comm, ← ZM, QM hx.2.2.1]
          _ ≤ _ := Qj (QU hx.2.1 _) a3.2
      exact a7.not_ge ((Qb _ (Zv hh)).trans e6)
    have he : x.2 ≤ (exponentCapSlot R s).2 := by
      cases hf : s.fixed
      · have hh := QS hx.1 k6
        simp only [exponentCapSlot, hf, Bool.false_eq_true, if_false]
        have d7 := hx.2.2.1
        omega
      · simp [exponentCapSlot, hf, hx.2.2.2 hf]
    exact .cons ⟨hx, he⟩ (ih z5)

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
  have fp : number (ss.map Slot.minimum) = A := exponentCapSlots_minimum_eq b
  have hA : 0 < A := fp ▸ (numericalFit_minimum_pos_le a8).1
  have jl : B - 1 < A * (R + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hA]
    exact Nat.lt_succ_self _
  have hR : number (xs ++ ys) < number (ss.map Slot.minimum) * (R + 1) := by
    rw [fp]
    omega
  exact numericalFit_cap a8 hR

/-- The abundancy index of a completion below `B` is bounded by the product
of its independently size-capped prime-power indices. -/
theorem abundancyIndex_le_exponentCap_of_matches_below {b : Box} {B : ℕ} {xs ys : Coordinates}
    (b9 : 1 < b.next) (a0 : Odd b.next) (a1 : b.Matches xs ys)
    (d2 : PrimeCoordinates (xs ++ ys)) (a7 : number (xs ++ ys) < B) :
    (number (xs ++ ys)).abundancyIndex ≤
      (divisorSum (exponentCapCoordinates B b) : ℚ) / (number (exponentCapCoordinates B b) : ℚ) := by
  have h := indices_le_exponentCap (match_capped_numericalFit b9 a0 a1 a7)
  change _ ≤ ((exponentCapCoordinates B b).map (λ x ↦ index x.1 x.2)).prod at h
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq d2, ← Nat.abundancyIndex] at h
  exact h

/-- A size-capped upper product at most two closes the box below `B`. -/
theorem closeBelow_of_exponentCap {b : Box} {B : ℕ} (b9 : 1 < b.next) (a0 : Odd b.next)
    (n2 : divisorSum (exponentCapCoordinates B b) ≤ 2 * number (exponentCapCoordinates B b)) :
    b.ClosedBelow B := by
  intro xs ys a1 d2 a7 hw _
  have h := abundancyIndex_le_exponentCap_of_matches_below b9 a0 a1 d2 a7
  let z := (number (exponentCapCoordinates B b) : ℚ)
  have hz : 0 ≤ z := by positivity
  have hh : (divisorSum (exponentCapCoordinates B b) : ℚ) ≤ 2 * z := by
    dsimp only [z]
    exact_mod_cast n2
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
    (n2 : List.Forall₂ (λ s x ↦ NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    List.Forall₂ Slot.Fits (ss.map (freezeSlot R)) xs := by
  induction hf with
  | nil => exact .nil
  | @cons s x ss xs hs _ ih =>
    cases n2 with
    | cons hc nx =>
      refine .cons ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩ (ih nx)
      intro h8
      change (s.fixed || decide (R < s.prime)) = true at h8
      obtain hf | c9 := Bool.or_eq_true_iff.mp h8
      · exact hs.2.2.2 hf
      · have et : Nat.log s.prime R = 0 := Nat.log_of_lt (Q4 c9)
        apply Nat.le_antisymm hs.2.2.1
        have ji := hc.2
        simp only [exponentCapSlot, et, Nat.add_zero, ite_self] at ji
        exact ji

theorem freezeSizeSlots_closes {B : ℕ} {b : Box} (b9 : 1 < b.next) (a0 : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedBelow B) : b.ClosedBelow B := by
  intro xs ys a1 d2 a7 hw b3
  have e3 := List.forall₂_take b.slots.length
    (match_capped_numericalFit b9 a0 a1 a7)
  rw [a1.1.length_eq] at e3
  have hx : (exponentCapSlots b).take xs.length = b.slots := by
    rw [← a1.1.length_eq]
    simp [exponentCapSlots]
  rw [hx, List.take_left] at e3
  exact h xs ys ⟨slots_fit_frozen a1.1 e3, a1.2⟩ d2 a7 hw b3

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
    obtain ⟨gu, b6⟩ := Z4.mp e1
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨a2, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih b6 hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih b6 hr
      have e5 : w ∉ t := λ d3 ↦ gu (List.mem_toFinset.mp (ht d3))
      refine ⟨insert w t, by simpa using QX w ht, ?_⟩
      rw [QE e5, hs]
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
    have b2 : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [b2] at e1 ⊢
    rw [List.sum_cons, ← Z8]
    apply ih e1 _ h.2
    have e5 : w ∉ ds.toFinset := by
      intro hw
      have b6 : (ds ++ [w]).Nodup := (QB.mp e1).1
      exact (QB.mp b6).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have y8 : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [y8]
    exact subsetSumIntervalInsert e5 a4 h.1

theorem cover_of_verified_divisor_interval {n a b : ℕ} {ds ws : List ℕ}
    (e1 : (ds ++ ws).Nodup)
    (f3 : ∀ d ∈ ds ++ ws, d ∣ n ∧ d < n)
    (m4 : bitIntervalOk ds a b = true)
    (ii : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  have b6 := (QB.mp e1).1
  have hc := cover_of_growIntervalOk e1 (cover_of_bitIntervalOk b6 m4) ii
  intro x a2 f7
  obtain ⟨t, ht, hs⟩ := hc x a2 f7
  exact ⟨t, λ d hd ↦ Nat.mem_properDivisors.mpr (f3 d (List.mem_toFinset.mp (ht hd))), hs⟩

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (jv : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans jv, hs⟩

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
    (o0 : a ≤ b) (ce : b ≤ ds.sum) :
    Covered n.properDivisors (ds.sum - b) (ds.sum - a) := by
  obtain ⟨b6, b4⟩ := divisorListOk_sound hd
  have hc := cover_mono c9 (cover_of_bitIntervalOk hs hb)
  rw [← sum_toFinset_of_nodup b6] at ce ⊢
  exact cover_mono b4 (subsetSumIntervalReflect hc o0 ce)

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
    have nw := cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2
    intro x hx hy
    exact nw x (h.2.1.trans hx) (hy.trans h.2.2)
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
    have n3 := List.mem_toFinset.mp hx
    rw [h.1.1.2] at n3
    exact List.mem_of_mem_take n3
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
      have cb : first % 2 = 0 ∨ first.minFac ≠ first := by simpa using hc
      rcases cb with he | hn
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
    intro q i6 k4
    omega
  | succ fuel ih =>
    rw [sweepReplay] at h
    split at h
    · intro q i6 k4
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
  · next i jump b2 =>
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
    (b1 : q < nextThreshold b)
    (c0 : divisorSum b.minimum < 2 * number b.minimum) :
    (2 * number b.minimum - divisorSum b.minimum) * q ≤ divisorSum b.minimum := by
  let d := 2 * number b.minimum - divisorSum b.minimum
  have hd : 0 < d := Q5 c0
  let k := divisorSum b.minimum / d
  have jj : q ≤ k := by
    obtain ⟨a, ha⟩ := hq
    change q < 2 * ((k + 1) / 2) + 1 at b1
    omega
  exact (Qb d jj).trans (Nat.mul_div_le _ _)

theorem sweep_threshold_closes {ss : List Slot} {p r : ℕ} {fallback : ℕ → List ℕ}
    (c0 : divisorSum (ss.map Slot.minimum) < 2 * number (ss.map Slot.minimum))
    (c7     : r = 0 →
      let b : Box := ⟨ss, p, 1⟩
      closeSweepOk fallback ss 5000 p (nextThreshold b) = true)
    (d0 : (⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  apply close_jump_next d0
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
    exact ZI h (Qe hu _)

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
      next m0     =>
        obtain ⟨hr, b9⟩ : 0 < b.remaining ∧ b.next < nextThreshold b := by simpa using m0
        obtain ⟨h₁, h₂⟩ := Zt.mp h
        rcases b with ⟨ss, p, r⟩
        cases r with
        | zero => exact (Nat.lt_irrefl 0 hr).elim
        | succ r =>
          have b6 : divisorSum (ss.map Slot.minimum) <
              2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge c3
          apply sweep_threshold_closes (fallback := fallback) b6 _ (ih (a2.trans b9) (nextThreshold_odd _) h₂)
          intro b2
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
            obtain ⟨d0, e9⟩ := Zt.mp h
            have d9 : Odd (p + 2) := by
              obtain ⟨k, hk⟩ := a0
              exact ⟨k + 1, by dsimp at hk; omega⟩
            have f2 : 1 < p + 2 := by dsimp at a2; omega
            apply close_split_next a0 (ih f2 d9 d0)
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
    have w8 := h (q - first) (Za.mpr (by omega))
    rw [show first + (q - first) = q by omega] at w8
    rcases w8 with he | bt
    · obtain ⟨k, hk⟩ := ho
      omega
    · exact (Bool.false_ne_true (bt.symm.trans (mayBeOddPrime_of_prime hp))).elim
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
    (d0 : (⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  apply close_jump_next d0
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
    exact ZI h (Qe hu _)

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
      next m0     =>
        obtain ⟨hr, b9⟩ : 0 < b.remaining ∧ b.next < nextThreshold b := by simpa using m0
        obtain ⟨h₁, h₂⟩ := Zt.mp h
        rcases b with ⟨ss, p, r⟩
        cases r with
        | zero => exact (Nat.lt_irrefl 0 hr).elim
        | succ r =>
          have b6 : divisorSum (ss.map Slot.minimum) <
              2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge c3
          apply literal_threshold_closes (acts := inputs.sweep ⟨ss, p, r + 1⟩) b6 _ (ih (a2.trans b9) (nextThreshold_odd _) h₂)
          intro b2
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
            obtain ⟨d0, e9⟩ := Zt.mp h
            have d9 : Odd (p + 2) := by
              obtain ⟨k, hk⟩ := a0
              exact ⟨k + 1, by dsimp at hk; omega⟩
            have f2 : 1 < p + 2 := by dsimp at a2; omega
            apply close_split_next a0 (ih f2 d9 d0)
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
    · next i jump b2 =>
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
    (d0 : (⟨ss, nextThreshold ⟨ss, p, r + 1⟩, r + 1⟩ : Box).Closed) :
    (⟨ss, p, r + 1⟩ : Box).Closed := by
  apply close_jump_next d0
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
    exact ZI h (Qe hu _)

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
    obtain ⟨⟨closed, input⟩, n6, h⟩ := Qa.mp h
    cases closed
    · simp only [Bool.false_eq_true, if_false] at h
      split at h
      · exact consumeMinimum_closes ‹_› h
      next c3      =>
        split at h
        · exact close_of_upperNum_le a2 ‹_›
        split at h
        next m0     =>
          obtain ⟨hr, b9⟩ : 0 < b.remaining ∧ b.next < nextThreshold b := by simpa using m0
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
              Qa.mp h
            obtain ⟨mid, y3, ay⟩ := hs
            apply stream_threshold_closes (readSweep := readSweep) (data := input) b6 _
              (ih (a2.trans b9) (nextThreshold_odd _) ay)
            intro b2
            subst r
            exact ⟨mid, by simpa using y3⟩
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
              obtain ⟨mid, d0, e9⟩ := Qa.mp h
              have d9 : Odd (p + 2) := by
                obtain ⟨k, hk⟩ := a0
                exact ⟨k + 1, by dsimp at hk; omega⟩
              have f2 : 1 < p + 2 := by dsimp at a2; omega
              apply close_split_next a0 (ih f2 d9 d0)
              intro hp
              exact ih f2 d9 (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using e9)
    · exact prune.sound n6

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
  have pe := (boxEqual_iff_eq q c).mp he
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
  intro q hq k4 hp a0
  by_cases e8 : q < boundedSweepEnd B ⟨ss, p, 1⟩
  · exact closedBelow_of_closed (consumeWholeSweep_closes h q hq e8 hp a0) B
  · intro xs ys hm hv b1 _ _
    have hy : ys = [] := Q6.mp hm.2.2
    have hx := Qk (number_pos (primeCoordinates_left hv).1) (minimum_dvd hm.1)
    have gw : 0 < number (ss.map Slot.minimum) := by
      have b8 := minimum_valid hm.1 (primeCoordinates_left hv)
      simp only [List.map_append, List.map_cons, List.map_nil] at b8
      exact number_pos (primeCoordinates_left b8).1
    have hu : (B - 1) / number (ss.map Slot.minimum) < q := by
      unfold boundedSweepEnd at e8
      change ¬ q < min (nextThreshold ⟨ss, p, 1⟩)
        (2 * (((B - 1) / number (ss.map Slot.minimum) + 1) / 2) + 1) at e8
      omega
    have a7 := Nat.lt_mul_of_div_lt hu gw
    rw [Nat.mul_comm] at a7
    dsimp only at hx
    rw [List.map_append] at hx
    change number (ss.map Slot.minimum ++ [(q, 1)]) ≤ number xs at hx
    rw [number_append, number_cons] at hx
    simp only [pow_one, show number [] = 1 from rfl, mul_one] at hx
    simp only [hy, Z5] at b1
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
    intro q hq k4 hp a0
    exact closedBelow_of_closed (consumeWholeSweep_closes h q hq k4 hp a0) B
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
    generalize fi : normalizeSlots (limited && fast) B b = normalized at h ⊢
    rw [fi] at f2 d9
    clear a2 a0
    rename_i iw iv ix
    clear iw iv ix fi b
    have a2 := f2
    have a0 := d9
    clear f2 d9
    split at h
    · next i s a7 =>
      have u3 : sizeFixedSlot B normalized = some (i, s) := by cases limited <;> cases fast <;> simp_all
      exact sizeFixedSlot_closes u3 a0 (ih a2 a0 h)
    · split at h
      · exact closedBelow_of_closed (close_of_ranked_upper a2 a0 ‹_›) B
      obtain ⟨⟨closed, input⟩, n6, h⟩ := Qa.mp h
      cases closed
      · simp only [Bool.false_eq_true, if_false] at h
        obtain ⟨⟨split, rest⟩, i2, h⟩ := Qa.mp h
        cases split with
        | some row =>
          obtain ⟨i, s⟩ := row
          dsimp only at h
          obtain ⟨mid, e7, q5⟩ := Qa.mp h
          apply oddSplit.sound i2 _ (ih a2 a0 q5)
          intro t4
          rw [if_pos t4] at e7
          exact ih a2 a0 e7
        | none =>
          dsimp only at h
          split at h
          · exact closedBelow_of_closed (consumeMinimum_closes ‹_› h) B
          next c3      =>
            split at h
            next m0     =>
              obtain ⟨hr, b9⟩ : 0 < normalized.remaining ∧ normalized.next < nextThreshold normalized := by simpa using m0
              obtain ⟨mid, y3, ay⟩ := Qa.mp h
              have d0 := ih (a2.trans b9) (nextThreshold_odd _) ay
              rcases normalized with ⟨ss, p, r⟩
              cases r with
              | zero => exact (Nat.lt_irrefl 0 hr).elim
              | succ r =>
                cases r with
                | zero => exact thresholdSweep_closes (limited := limited) (by simpa using y3) d0 rfl
                | succ r =>
                  apply closeBelow_jump_next d0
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
                  exact ZI b7 (Qe hu _)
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
                  · obtain ⟨mid, d0, e9⟩ := Qa.mp h
                    have d9 : Odd (p + 2) := by
                      obtain ⟨k, hk⟩ := a0
                      exact ⟨k + 1, by dsimp at hk; omega⟩
                    have f2 : 1 < p + 2 := by dsimp at a2; omega
                    apply closeBelow_split_next a0 (ih f2 d9 d0)
                    intro hp
                    exact ih f2 d9 (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using e9)
      · exact prune.sound n6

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
    intro d hd d' n5 h
    subst d'
    exact (Q3.mp d4) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr n5)
  have hg := cover_of_growIntervalOk e1 (by simpa using a4)
    (growIntervalOk_of_prefixGapBound d8 g9)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (i0 : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr i0).symm.pow_right b).sum_divisors_mul,
    Qu hp]

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (i0 : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let a5 := sumDivisors_coprime_prime_power hp i0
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
    (hu : 0 < u) (hp : p.Prime) (i0 : ¬ p ∣ u) (b6 : ds.Nodup)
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
  intro m n v T U a4 h7 m3
  let ws := ds.map (v * ·)
  have hv : 0 < v := Qz hp.pos _
  have hm : 0 < m := Qm hu (Qz hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have m8 : ¬ v ∣ m := by
    intro s5
    apply i0
    apply (Ze (Qz hp.pos a)).mp
    simpa only [v, m, pow_succ, Q8 p, Q8 u] using s5
  have p1 {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, b2⟩ := Q1.mp (List.mem_toFinset.mp hd)
    exact ⟨e, f9 ▸ List.mem_toFinset.mpr he, b2.symm⟩
  have d4 : Disjoint m.properDivisors ws.toFinset := by
    apply Q3.mpr
    intro d hd n5
    obtain ⟨e, _, rfl⟩ := p1 n5
    exact m8 ((Qg v e).trans (Nat.mem_properDivisors.mp hd).1)
  have dl : ws.Nodup := b6.map (mul_right_injective₀ hv.ne')
  have a5 : ws.sum = v * U := by
    unfold U
    rw [← f9, sum_toFinset_of_nodup b6]
    simpa only [List.map_id, ws, id_eq] using ZF ds id v
  have hc := cover_of_fresh_prefixGapBound a4 dl d4 (d8.scale v) h7
  rw [a5] at hc
  have e5 : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Zj.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := p1 h
      exact m8 ⟨e, he⟩
  have gx := subsetSumIntervalInsert e5 hc (by omega : C + m ≤ T + v * U - C + 1)
  have b4   : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have v1 : m < n := by
      rw [hn]
      simpa only [mul_one] using Qf hp.one_lt hm
    have q8 : m ∣ n := hn ▸ Qg m p
    intro d hd
    rcases QH.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨q8, v1⟩
    rcases Zj.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans q8, (Nat.mem_properDivisors.mp hd).2.trans v1⟩
    · obtain ⟨e, he, rfl⟩ := p1 hd
      obtain ⟨c8, b1⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [Q8 u v]
      exact Nat.mem_properDivisors.mpr ⟨Zy v c8, Qf b1 hv⟩
  have p9 : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp i0
  rw [p9, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono b4 gx

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (i0 : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp i0 (a + 1), sumDivisors_coprime_prime_power hp i0 a,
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
    (hu : 0 < u) (hp : p.Prime) (i0 : ¬ p ∣ u) (hC : 0 < C) (b6 : ds.Nodup)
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
  intro m v T U a4 h7 m3 j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have o3 {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Qb p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Qr (2 * C - 1) hp.pos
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
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp i0
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp i0 b6 f9 d8 hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (o3 hs).trans (Qe hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := o3 hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Qe (Qe hS _) 1)
  have bb (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨a4, h7, m3⟩
    | succ i ih => exact g2 (a + i) ih.1 ih.2.1 ih.2.2
  exact (bb j).1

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
  have ap : u < u * q := by
    simpa only [mul_one] using Qf hq.one_lt hu
  have b4 : u.properDivisors ⊆ (u * q).properDivisors := by
    intro d hd
    obtain ⟨c8, b1⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨c8.trans (Qg u q), b1.trans ap⟩
  have a5 (d : ℕ) : (∑ x ∈ u.properDivisors.filter (· < d), x) ≤
      ∑ x ∈ (u * q).properDivisors.filter (· < d), x := by
    apply Qq
    intro x hx
    obtain ⟨hx, b1⟩ := Zx.mp hx
    exact Zx.mpr ⟨b4 hx, b1⟩
  intro d hd
  obtain ⟨c8, k0⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul c8
  rcases (QR hq).mp hb with hb | hb
  · subst b
    simp only [mul_one]
    have od := Qk hu ha
    by_cases h : a = u
    · subst a
      have hB : 2 * u - ∑ d ∈ u.divisors, d ≤ G := le_max_right _ _
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hB
      have gc : u.properDivisors.filter (· < u) = u.properDivisors :=
        Finset.filter_true_of_mem λ d hd ↦ (Nat.mem_properDivisors.mp hd).2
      have hs := a5 u
      rw [gc] at hs
      omega
    · have fk : a ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨ha, lt_of_le_of_ne od h⟩
      exact (hg a fk).trans (Nat.add_le_add ((Qr g hq.pos).trans d7) (a5 a))
  · subst b
    have fk : a ∈ u.properDivisors := Nat.mem_properDivisors.mpr
      ⟨ha, (Nat.mul_lt_mul_right hq.pos).mp k0⟩
    rw [Q8 a q]
    have h7 : (u.properDivisors.filter (· < a)).image (q * ·) ⊆
        (u * q).properDivisors.filter (· < q * a) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Z0.mp hx
      obtain ⟨hy, jx⟩ := Zx.mp hy
      obtain ⟨dk, kv⟩ := Nat.mem_properDivisors.mp hy
      refine Zx.mpr ⟨?_, Qf jx hq.pos⟩
      rw [Q8 u q]
      exact Nat.mem_properDivisors.mpr ⟨Zy q dk, Qf kv hq.pos⟩
    have q2 := Qq (f := λ x : ℕ ↦ x) h7
    rw [Finset.sum_image (λ _ _ _ _ h ↦ mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at q2
    exact (Qb q (hg a fk)).trans (by
      rw [Nat.mul_add]
      exact Nat.add_le_add d7 q2)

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
    obtain ⟨c9, a3⟩ := Q0.mp hs.pairwise
    refine ⟨?_, ih a3.sortedLT ?_⟩
    · have y1 : ds.filter (λ d ↦ decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (c9 d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, y1] using hw
    · intro d hd
      have hh := hg d (Qh _ hd)
      simpa [List.filter_cons, c9 d hd, Z8] using hh

/-- Sorting the proper divisors gives a duplicate-free increasing list
whose prefix gap is bounded by `g`. -/
theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d d3
  rw [← sum_filtered_toFinset_eq_listSum (QG _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr d3)

private theorem le_gap_add_sum_smaller_of_prefixGapBound {ds : List ℕ} {g d : ℕ}
    (hg : PrefixGapBound g ds) (hd : d ∈ ds) :
    d ≤ g + (ds.filter (λ x ↦ decide (x < d))).sum := by
  induction ds generalizing g with
  | nil => simp at hd
  | cons w ds ih =>
    rcases hg with ⟨hw, a3⟩
    by_cases h : w < d
    · have d3 : d ∈ ds := (Q2.mp hd).resolve_left (by omega)
      simpa [List.filter_cons, h, Z8] using ih a3 d3
    · exact ((ZQ h).trans hw).trans (QP _ _)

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
  have pn : d ≤ T := single_le_sum (f := λ x : ℕ ↦ x) (λ _ _ ↦ ZJ _) hd
  have pq : 2 * C ≤ T := hC
  have ow : S + G < d := by omega
  obtain ⟨x, hx, n3, t, b4, a5⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases dx : S + 1 + G ≤ C
      · obtain ⟨x, hx, n3, hp⟩ := d5 (S + 1) dx
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := g1 C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := g1 (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, kt, t, ht, hs⟩ := d5 j hj
        have o7 := QL (f := λ v : ℕ ↦ v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at o7
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at kt
          omega
        · dsimp [j] at hz
          omega
        · omega
  have c9 : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Zx.mpr ⟨b4 hv, ?_⟩
    have d7 : v ≤ ∑ k ∈ t, k := single_le_sum (f := λ k : ℕ ↦ k) (λ _ _ ↦ ZJ _) hv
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
  obtain ⟨i, hi, m4⟩ := h j (by omega)
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn m4⟩

def lowModulusOk (ds : List ℕ) (C M : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range C).all (λ i ↦ !(decide (M ∣ i)) || bits.testBit i)

theorem lowModulusOk_sound {ds : List ℕ} {C M : ℕ} (hn : ds.Nodup)
    (h : lowModulusOk ds C M = true) : ∀ i < C, M ∣ i → HasSubsetSum ds.toFinset i := by
  intro i hi hd
  simp only [lowModulusOk, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact testBit_subsetBits hn ((h i hi).resolve_left λ w8 ↦ w8 hd)

theorem pseudoperfect_of_central_and_modulus {n C M : ℕ}
    (hA : n.Abundant) (hc : C ≤ n)
    (a4 : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (c9 : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x)
    (hm : M ∣ 2 * n) (hs : M ∣ ∑ d ∈ n.divisors, d) : n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have ha : n < T := hA
  have b2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at b2
  have c8 : M ∣ excess := by
    have hd := Z1 hs hm
    rwa [b2, show T + n - 2 * n = excess by dsimp [excess]; omega] at hd
  have ao : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < C
    · exact c9 excess h c8
    · exact a4 excess (by omega) (by dsimp [excess]; omega : excess ≤ T - C)
  obtain ⟨t, ht, a5⟩ := ao
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have k2 := QL (f := λ v : ℕ ↦ v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at k2
  dsimp [excess] at a5
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

/-- Append fresh weights in increasing order. The sum of the fresh weights
smaller than `d` is the extra budget available when inserting `d`. -/
theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (a4 : Covered D C (T - C)) (fe : Disjoint D E)
    (g2 : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using a4
  | insert d E b1 ih =>
    have b6 : d ∉ E := λ hd ↦ (ZP d) (b1 d hd)
    have w9 (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (fe.mono_right (ZK _ _)) (λ x hx ↦ by
      have h := g2 x (Finset.mem_insert_of_mem hx)
      rwa [w9 x (b1 x hx).le] at h)
    have hb := g2 d (ZE _ _)
    rw [w9 d le_rfl, Finset.filter_true_of_mem b1] at hb
    have e5 : d ∉ D ∪ E := by
      have nt : d ∉ D := λ hd ↦
        (Q3.mp fe) hd (ZE _ _)
      simp [nt, b6]
    have cb := subsetSumIntervalInsert e5 hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [QE b6, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact cb

/-- A gap bound for the old proper divisors gives a central interval lift
for a prime already present. The divisors of the prime-free cofactor supply
a disjoint budget for the new weights. -/
theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (j6 : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T d8 a4 c2
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Qm hu (Qz hq.pos a)
  have ka : n < n * q := by
    simpa only [mul_one] using Qf hq.one_lt hn
  have ol : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨f3, b1⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨f3.trans (Qg n q), b1.trans ka⟩
  have be : Disjoint D E := Finset.sdiff_disjoint.symm
  have fl : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset ol)
  have ed : q ∣ n := by
    have ml : q ∣ q ^ a := by
      simpa only [pow_one] using Zq q ha
    exact QI ml u
  have hU : u.divisors ⊆ D := by
    have f1 : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have ap : u < n := by
      simpa only [mul_one] using Qf f1 hu
    intro d hd
    have jo := QK hd
    exact Nat.mem_properDivisors.mpr
      ⟨jo.trans (Qg u (q ^ a)), (Qk hu jo).trans_lt ap⟩
  have g2    (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨kf, v5⟩ := ZR.mp hd
    obtain ⟨f3, b1⟩ := Nat.mem_properDivisors.mp kf
    have bl : q ∣ d := by
      by_contra e5
      have i4 := (hq.coprime_iff_not_dvd.mpr e5).symm
      have ca := i4.dvd_of_dvd_mul_right f3
      have k0 : d < n := lt_of_le_of_ne (Qk hn ca)
        (λ b2 ↦ e5 (b2.symm ▸ ed))
      exact v5 (Nat.mem_properDivisors.mpr ⟨ca, k0⟩)
    obtain ⟨w, rfl⟩ := bl
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Ze hq.pos).mp (by simpa only [Q8 n q] using f3),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [Q8 n q] using b1)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have u5     : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Z0.mp hx
      obtain ⟨kw, ku⟩ := Zx.mp hy
      obtain ⟨dk, dj⟩ := Nat.mem_properDivisors.mp kw
      by_cases d3 : q * y ∈ D
      · exact Finset.mem_union_left _ d3
      · have y2 : q * y ∈ (n * q).properDivisors := by
          rw [Q8 n q]
          exact Nat.mem_properDivisors.mpr ⟨Zy q dk, Qf dj hq.pos⟩
        exact Finset.mem_union_right _ (Zx.mpr
          ⟨ZR.mpr ⟨y2, d3⟩, Qf ku hq.pos⟩)
    have oi : Disjoint u.divisors I := by
      apply Q3.mpr
      intro x hx ky
      obtain ⟨y, _, rfl⟩ := Z0.mp ky
      exact j6 ((Qg q y).trans (QK hx))
    have dt := Qq (f := λ x : ℕ ↦ x)
      (Z2 (hU.trans Finset.subset_union_left) u5)
    rw [Zh oi, Zh (be.mono_right (Finset.filter_subset _ _))] at dt
    have fa := Qb q (d8 w hw)
    rw [Nat.mul_add] at fa
    have iz : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (λ _ _ _ _ h ↦ mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at fa
    rw [← iz] at fa
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at dt
    omega
  have hf := cover_of_fresh_finset_steps a4 be g2
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Zh be, fl] at hf
  exact hf

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨c8, k0⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨c8.trans h, k0.trans_le (Qk hm h)⟩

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
    intro nc f6
    have hk : 0 < k := ZA nc
    have ff := ih hk (λ p hp mr ↦ f6 p hp (QI mr q))
    let n := u * k
    have hn : 0 < n := Qm hu hk
    have jh : u ∣ n := Qg u k
    have b4 := properDivisorSubsetOfDvd hn jh
    have d8 : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Qq b4))
        ff (d5.mono b4)
    obtain ⟨j6, c2⟩ := f6 q hq (Qg q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have mi : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have ed : q ∣ n := Qp j6 k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' ed
    have dq : v * q ^ n.factorization q = n :=
      (Q8 _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have gd : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd jh q)
    have d1 : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      c2.trans (Qe (Qq gd) 1)
    have t3 := cover_raise_existing_prime (C := C) (G := G) hv hq mi ha
      (by simpa only [dq] using d8) (by simpa only [dq] using ff) d1
    simpa only [dq, n, Nat.mul_assoc, Q8 k q] using t3

end OddWeirdSubproblems

namespace OddWeirdSubproblems

/-- Saturating at most \(r\) fresh prime factors above \(t\) bounds the
deficiency of the current prefix. -/
theorem freshPrime_deficiency_lt {u s t r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hs : s ≤ 2 * u)
    (d6 : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u := by
  have j2 : (0 : ℚ) < u := by exact_mod_cast hu
  have s6 : (1 : ℚ) < t := by exact_mod_cast ht
  have x4 : (0 : ℚ) < t := zero_lt_one.trans s6
  have hz : (0 : ℚ) < ((t : ℚ) - 1) / t := div_pos (Zc.mpr s6) x4
  have eb : ((t : ℚ) / ((t : ℚ) - 1)) ^ r =
      ((((t : ℚ) - 1) / t) ^ r)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [eb, ← div_eq_mul_inv, lt_div_iff₀ (Qz hz r)] at d6
  have fr : ((t : ℚ) - 1) / t - 1 = -(1 / (t : ℚ)) := by
    rw [sub_div, div_self x4.ne', sub_sub_cancel_left]
  have cd := one_add_mul_sub_le_pow ((by norm_num : (-1 : ℚ) ≤ 0).trans hz.le) r
  rw [fr, mul_neg, ← sub_eq_add_neg, mul_one_div] at cd
  have e6 := Z9
    ((lt_div_iff₀ j2).mp ((Qi cd (by norm_num : (0 : ℚ) ≤ 2)).trans_lt
      d6)) x4
  have fg : 2 * (1 - (r : ℚ) / t) * (u : ℚ) * (t : ℚ) =
      2 * (u : ℚ) * (t : ℚ) - 2 * (r : ℚ) * (u : ℚ) := by
    calc
      _ = 2 * (u : ℚ) * ((1 - (r : ℚ) / t) * (t : ℚ)) := by ring
      _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ x4.ne']; ring
  rw [fg] at e6
  have hq : (2 * (u : ℚ) - s) * (t : ℚ) < 2 * (r : ℚ) * (u : ℚ) := by
    nlinarith only [e6]
  exact_mod_cast (show (((2 * u - s : ℕ) : ℚ) * (t : ℚ)) < 2 * (r : ℚ) * (u : ℚ) by
    simpa only [QW hs, Nat.cast_mul, Nat.cast_ofNat] using hq)

/-- The bound on the next prime and the accompanying lower bound on the sum
of the proper divisors, written without rational denominators. -/
theorem freshPrimeBudget_of_ratio {u s t P r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (dr : u ≤ s) (hs : s ≤ 2 * u) (hP : 2 * r ≤ P) (m7 : P ≤ t)
    (d6 : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u ∧ (P - 2 * r) * u < P * (s - u) := by
  have t8 := freshPrime_deficiency_lt hu ht hs d6
  have bc := (Qb (2 * u - s) m7).trans_lt t8
  have a5 : 2 * u - s + (s - u) = u := by omega
  have h₁ := congrArg (λ n : ℕ ↦ P * n) a5
  have h₂ := congrArg (λ n : ℕ ↦ n * u) (Qd hP)
  simp only [Nat.mul_add, Nat.add_mul] at h₁ h₂
  rw [Nat.mul_comm (2 * u - s) P] at bc
  exact ⟨t8, by omega⟩

/-- The fresh-prime budget for a deficient prefix, given a saturated upper
bound from its smallest possible new prime. -/
theorem freshPrimeBudget {u t P r : ℕ} (hu : 0 < u) (c0 : u.Deficient)
    (ht : 1 < t) (hP : 2 * r ≤ P) (m7 : P ≤ t)
    (d6 : 2 < u.abundancyIndex * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have a5 : (∑ d ∈ u.divisors, d) = (∑ d ∈ u.properDivisors, d) + u :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have dr : u ≤ ∑ d ∈ u.divisors, d := by omega
  have hs : (∑ d ∈ u.divisors, d) ≤ 2 * u := by
    unfold Nat.Deficient at c0
    omega
  have h := freshPrimeBudget_of_ratio hu ht dr hs hP m7 d6
  simpa only [a5, Nat.add_sub_cancel_right] using h

/-- The divisor-sum ratio of a fresh cofactor with at most (r) prime
factors is at most the product obtained by saturating each at (t). -/
theorem abundancyIndex_le_pow_of_fresh_primes {v t r : ℕ} (hv : 0 < v) (ht : 1 < t)
    (j4 : v.primeFactors.card ≤ r) (g0 : ∀ p ∈ v.primeFactors, t ≤ p) :
    v.abundancyIndex ≤ ((t : ℚ) / ((t : ℚ) - 1)) ^ r := by
  let localIndex (p : ℕ) : ℚ :=
    (∑ i ∈ Finset.range (v.factorization p + 1), (p : ℚ) ^ i) /
      (p : ℚ) ^ v.factorization p
  have ev : v.abundancyIndex = ∏ p ∈ v.primeFactors, localIndex p := by
    have g3 := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hv.ne'
    rw [Qs] at g3
    simp only [mul_one] at g3
    rw [Nat.abundancyIndex, g3]
    conv_lhs => arg 2; rw [Nat.prod_primeFactors_pow_factorization hv.ne']
    simp only [localIndex, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Zi]
  have s6 : (1 : ℚ) < t := by exact_mod_cast ht
  have u9 : (1 : ℚ) ≤ (t : ℚ) / ((t : ℚ) - 1) := by
    exact (one_le_div (Zc.mpr s6)).mpr (by linarith)
  rw [ev]
  refine (Finset.prod_le_prod (g := λ _ ↦ (t : ℚ) / ((t : ℚ) - 1))
    (λ p _ ↦ ?_) (λ p hp ↦ ?_)).trans ?_
  · unfold localIndex
    exact Z7 (Finset.sum_nonneg λ _ _ ↦ Z6 (QT p) _)
      (Z6 (QT p) _)
  · have c4  : (t : ℚ) ≤ p := by exact_mod_cast g0   p hp
    have ef := s6.trans_le c4
    calc
      localIndex p ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        unfold localIndex
        rw [div_le_div_iff₀ (Qz (show (0 : ℚ) < p by linarith) _) (Zc.mpr ef),
          geom_sum_mul, pow_succ]
        linarith
      _ ≤ (t : ℚ) / ((t : ℚ) - 1) := by
        rw [div_le_div_iff₀ (Zc.mpr ef) (Zc.mpr s6)]
        nlinarith
  · rw [Finset.prod_const]
    exact pow_le_pow_right₀ u9 j4

/-- Apply the budget to an actual abundant coprime extension whose fresh
primes are at least (t). -/
theorem freshPrimeBudget_of_coprime_completion {u v t P r : ℕ}
    (c0 : u.Deficient) (i4 : u.Coprime v) (w1 : (u * v).Abundant)
    (ht : 1 < t) (hP : 2 * r ≤ P) (m7 : P ≤ t)
    (j4 : v.primeFactors.card ≤ r) (g0 : ∀ p ∈ v.primeFactors, t ≤ p) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hu := Nat.pos_of_mul_pos_right w1.pos
  have hv := ZA w1.pos
  have ew := Nat.abundant_iff_two_lt_abundancyIndex.mp w1
  have e6 : (u * v).abundancyIndex = u.abundancyIndex * v.abundancyIndex := by
    simp only [Nat.abundancyIndex, i4.sum_divisors_mul, Nat.cast_mul, div_mul_div_comm]
  rw [e6] at ew
  have cn : 0 ≤ u.abundancyIndex := by unfold Nat.abundancyIndex; positivity
  exact freshPrimeBudget hu c0 ht hP m7
    (ew.trans_le   (Qi
      (abundancyIndex_le_pow_of_fresh_primes hv ht j4 g0) cn))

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
    (f8 : ∀ b ∈ full, ¬ p ∣ b) (y0 : (primeLayers p full e).Nodup) (a3 : tail.Nodup) :
    (primeLayers p full e ++ tail.map (p ^ e * ·)).Nodup := by
  apply QB.mpr
  refine ⟨y0, a3.map (mul_right_injective₀ (pow_ne_zero e hp.ne')), ?_⟩
  intro d hd d' n5 b2
  obtain ⟨j, hj, b, hb, rfl⟩ := mem_primeLayers.mp hd
  obtain ⟨b', _, rfl⟩ := Q1.mp n5
  have f1 : p ^ (j + 1) ∣ p ^ e * b' :=
    (Zq p (Zv hj)).trans (Qg _ _)
  rw [← b2, pow_succ] at f1
  exact f8 b hb ((Ze (Qz hp j)).mp f1)

/-- The layered list enumerates the proper divisors exactly once. -/
theorem primePowerProperDivisorList_spec {u p e : ℕ} {ds : List ℕ} (hu : 0 < u)
    (hp : p.Prime) (i0 : ¬ p ∣ u) (b6 : ds.Nodup) (f9 : ds.toFinset = u.properDivisors) :
    (primePowerProperDivisorList u p e ds).Nodup ∧
      (primePowerProperDivisorList u p e ds).toFinset = (u * p ^ e).properDivisors := by
  let full := ds ++ [u]
  have t7 : u ∉ ds := λ h ↦ Nat.self_notMem_properDivisors (f9 ▸ List.mem_toFinset.mpr h)
  have f8 : full.toFinset = u.divisors := by
    rw [← Nat.insert_self_properDivisors hu.ne', ← f9]
    ext d
    simp [full]
  have cz : full.Nodup := by
    apply QB.mpr
    refine ⟨b6, by simp, ?_⟩
    intro b hb c hc jq
    rw [List.mem_singleton.mp hc] at jq
    exact t7 (jq ▸ hb)
  have v3 (b : ℕ) (hb : b ∈ full) : b ∣ u :=
    QK (f8 ▸ List.mem_toFinset.mpr hb)
  have d4 (b : ℕ) (hb : b ∈ full) : ¬ p ∣ b := λ hd ↦ i0 (hd.trans (v3 b hb))
  have y0 (j : ℕ) : (primeLayers p full j).Nodup := by
    induction j with
    | zero => simp [primeLayers]
    | succ j ih => exact nodup_append_primeLayer hp.pos d4 ih cz
  refine ⟨nodup_append_primeLayer hp.pos d4 (y0 e) b6, ?_⟩
  ext d
  change d ∈ (primeLayers p full e ++ ds.map (p ^ e * ·)).toFinset ↔ _
  rw [List.mem_toFinset, List.mem_append, mem_primeLayers, List.mem_map, Nat.mem_properDivisors]
  constructor
  · rintro (⟨j, hj, b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · have m1 := v3 b hb
      refine ⟨?_, ?_⟩
      · simpa only [Q8 u (p ^ e)] using mul_dvd_mul (Zq p hj.le) m1
      · calc
          _ ≤ p ^ j * u := Qb _ (Qk hu m1)
          _ < p ^ e * u := Qw (pow_lt_pow_right₀ hp.one_lt hj) hu
          _ = _ := Q8 _ _
    · obtain ⟨m1, b1⟩ := Nat.mem_properDivisors.mp (f9 ▸ List.mem_toFinset.mpr hb)
      rw [Q8 u (p ^ e)]
      exact ⟨Zy _ m1, Qf b1 (Qz hp.pos e)⟩
  · rintro ⟨f3, b1⟩
    obtain ⟨b, q, m1, hq, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul f3
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hq
    by_cases pk : j = e
    · subst j
      have ba : b ∈ u.properDivisors := Nat.mem_properDivisors.mpr
        ⟨m1, (Nat.mul_lt_mul_right (Qz hp.pos e)).mp b1⟩
      exact Or.inr ⟨b, List.mem_toFinset.mp (f9.symm ▸ ba), Q8 _ _⟩
    · have ba : b ∈ u.divisors := Zg.mpr ⟨m1, hu.ne'⟩
      exact Or.inl ⟨j, by omega, b, List.mem_toFinset.mp (f8.symm ▸ ba), Q8 _ _⟩

private theorem prefixGapBound_mono {G H : ℕ} {ds : List ℕ}
    (h : PrefixGapBound G ds) (ju : G ≤ H) : PrefixGapBound H ds := by
  induction ds generalizing G H with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, a3⟩ := h
    exact ⟨hd.trans ju, ih a3 (Qe ju d)⟩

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
  simpa only [List.map_id, id_eq] using ZF ds id v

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
  have oj : F 0 = f := by simp [F]
  have hF (i : ℕ) : F (i + 1) =
      (p ^ i * f + p ^ i * ((p - 1) * f)) -
        (s * (∑ k ∈ range i, p ^ k) + p ^ i * s) := by
    have ms : f + (p - 1) * f = p * f := by
      calc
        _ = (1 + (p - 1)) * f := by rw [Nat.add_mul, one_mul]
        _ = _ := by rw [show 1 + (p - 1) = p by omega]
    dsimp only [F]
    rw [sum_range_succ, Nat.mul_add, Q8 s (p ^ i), ← Nat.mul_add, ms,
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
    have hh := hm (ZJ j)
    rw [oj] at hh
    exact hh.trans (le_max_left _ _)

/-- The layered enumeration is duplicate-free, contains exactly the proper
divisors of `u * p ^ e`, and has the endpoint bound computed by `layeredGapBound`. -/
theorem layeredGapBound_sound {u p e g : ℕ} {ds : List ℕ} (hu : 0 < u)
    (hp : p.Prime) (i0 : ¬ p ∣ u) (b6 : ds.Nodup) (f9 : ds.toFinset = u.properDivisors)
    (d8 : PrefixGapBound g ds) :
    let ws := primePowerProperDivisorList u p e ds
    ws.Nodup ∧ ws.toFinset = (u * p ^ e).properDivisors ∧
      PrefixGapBound (layeredGapBound u p (∑ d ∈ u.divisors, d) g e) ws := by
  obtain ⟨hn, hd⟩ := primePowerProperDivisorList_spec (e := e) hu hp i0 b6 f9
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
    have v2 : full.sum = s := by simp [full, hs]
    have f8 : PrefixGapBound f full := by
      apply prefixGapBound_append (prefixGapBound_mono d8 (le_max_left g (2 * u - s)))
      refine ⟨?_, trivial⟩
      have hf : 2 * u - s ≤ f := le_max_right _ _
      omega
    have im : max f (p ^ e * f - s * (∑ i ∈ range e, p ^ i)) ≤ H := by
      rw [Nat.geomSum_eq hp.two_le]
      exact le_max_left _ _
    have gm : p ^ (e + 1) * g - s * (∑ i ∈ range (e + 1), p ^ i) ≤ H := by
      rw [Nat.geomSum_eq hp.two_le]
      exact le_max_right _ _
    have hb (j : ℕ) (hj : j < e + 1) : p ^ j * f - full.sum * (∑ i ∈ range j, p ^ i) ≤ H := by
      rw [v2]
      exact (layerGap_le_endpoints hp.one_lt.le (Nat.le_of_lt_succ hj)).trans im
    change PrefixGapBound H (primeLayers p full (e + 1) ++ ds.map (p ^ (e + 1) * ·))
    apply prefixGapBound_append (prefixGapBound_primeLayers f8 hb)
    exact prefixGapBound_mono (d8.scale (p ^ (e + 1))) (by rw [sum_primeLayers, v2]; omega)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def coordinateGap : Coordinates → ℕ
  | [] => 0
  | (p, e) :: xs => layeredGapBound (number xs) p (divisorSum xs) (coordinateGap xs) e

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply QD.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := Q1.mp hw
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
      ⟨λ x hx ↦ hv.1 x (Qh _ hx), (Q0.mp hv.2).2⟩
    have hp := hv.1 (p, e) (by simp)
    have hf := hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp a3.1
      (λ x hx ↦ Nat.ne_of_lt ((Q0.mp hv.2).1 x hx)))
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
  have o8 : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    Zw.mpr (hv.2.imp λ h ↦ Nat.ne_of_lt h)
  have bp := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (bp.map Prod.fst).nodup_iff.mp o8
    exact (Z4.mp hd).1
  have d4 (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨f4, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp f4.1 d4), ?_⟩
  have g7 := (bp.map (λ x ↦ x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using g7

/-- A covered interval reaching the midpoint of the full divisor total
extends to its reflection by taking complements. -/
theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (a2 : lo ≤ hi)
    (f7 : hi ≤ ∑ d ∈ n.properDivisors, d)
    (y3 : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases n3 : x ≤ hi
  · exact h x hx n3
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
    Qu hp, ← powerSum_eq_sum, ← divisorSum_eq hv] at hs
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
  have j8 : ∑ d ∈ (number rest).properDivisors, d = divisorSum rest - number rest := by
    have ht := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number rest)
    rw [← divisorSum_eq f4] at ht
    dsimp [rest] at ht ⊢
    omega
  have w4 := cover_raise_coprime_prime_power_add (a := a)
    (number_pos f4.1) hp hf h.2.2.1 hd f9 d8
    (by rw [a5]; exact a4) (by rw [a5]; exact h.2.2.2.1)
    (by rw [a5, j8]; exact h.2.2.2.2) (e - a)
  rw [QM h.2.1, ← g7] at w4
  have hT := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hT
  rw [show divisorSum fs - number fs = ∑ d ∈ (number fs).properDivisors, d by omega]
  exact w4

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem affine_mul_bound_of_le {base u a b c : ℕ}
    (b7 : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have o0 : a ≤ b := (Qt b7).mp (ZI (QP _ _) h)
  have hd := Qb (b - a) hu
  have hb := Qd o0
  have fh := congrArg (· * base) hb
  have cc := congrArg (· * u) hb
  rw [Nat.add_mul] at fh cc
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
    (d1 : FreshIntervalBudget base P r C G M) (b7 : 0 < base) (d7 : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (m7 : P ≤ p)
    (hp : p.Prime) (i0 : ¬ p ∣ u) (c0 : u.Deficient)
    (i4 : u.Coprime v) (hA : (u * v).Abundant)
    (j4 : v.primeFactors.card ≤ r) (g0 : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (d8 : GapUpTo u G)
    (a4 : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  let delta := 2 * u - ∑ d ∈ u.divisors, d
  let k := 2 * C - 1
  have hu := b7.trans_le d7
  have s9 : 0 < P := ZJ _ |>.trans_lt hP
  have hT : T < u := c0
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
  have n9 : 0 < delta := by dsimp [delta, T] at *; omega
  have oh : 0 < M := Zo hM n9
  have bd := Qk n9 hM
  have ⟨w7, s3⟩ :=
    freshPrimeBudget_of_coprime_completion c0 i4 hA hp.one_lt hP.le m7 j4 g0
  change delta * p < 2 * r * u at w7
  change (P - 2 * r) * u < P * T at s3
  have ob : (2 * r * G * P) * u + M * (k * P) ≤ (M * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le b7 d7
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using d1.1
  have fh  : p * G + k ≤ T := by
    apply (Qt (Qm oh s9)).mp
    calc
      (p * G + k) * (M * P) ≤ (2 * r * G * P) * u + M * (k * P) := by
        have hm := Qc (G * P)
          ((Qc p bd).trans w7.le)
        rw [Nat.add_mul]
        apply Nat.add_le_add
        · simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hm
        · exact le_of_eq (by ac_rfl)
      _ ≤ (M * (P - 2 * r)) * u := ob
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Qb M s3.le
  have oa : P * u + k * P ≤ ((P + 1) * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le b7 d7
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using d1.2
  have cc  : u + k ≤ (p + 1) * T := by
    apply (Qt s9).mp
    calc
      (u + k) * P = P * u + k * P := by rw [Nat.add_mul, Q8 u P]
      _ ≤ ((P + 1) * (P - 2 * r)) * u := oa
      _ ≤ ((P + 1) * T) * P := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Qb (P + 1) s3.le
      _ ≤ ((p + 1) * T) * P := by
        exact Qc P (Qc T (Zf m7))
  have ha := cover_raise_coprime_prime_power_add (a := 0) hu hp i0 hC
    (QG _ _) (Finset.sort_toFinset _ _) d8.prefixGapBound_sort
  simp only [pow_zero, mul_one, zero_add, pow_one] at ha
  refine ha a4 (by dsimp [k] at fh; omega) ?_ a
  change u + 2 * C ≤ T + p * T + 1
  rw [Nat.add_mul, Nat.one_mul] at cc
  dsimp [k] at cc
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
    · rcases (QR (b8 y (by simp))).mp (hp.dvd_of_dvd_pow h) with h | h
      · exact (hp.ne_one h).elim
      · exact ⟨y, by simp, h.symm⟩
    · obtain ⟨q, hq, he⟩ := ih (λ x hx ↦ b8 x (Qh _ hx)) h
      exact ⟨q, Qh _ hq, he⟩

theorem primeFactors_card_number_le {ys : Coordinates} (hv : ∀ x ∈ ys, x.1.Prime) :
    (number ys).primeFactors.card ≤ ys.length := by
  have b4 : (number ys).primeFactors ⊆ (ys.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨x, hx, he⟩ := coordinatePrime_dvd_exists
      (Nat.prime_of_mem_primeFactors hp) hv (Nat.dvd_of_mem_primeFactors hp)
    exact List.mem_toFinset.mpr (Q1.mpr ⟨x, hx, he⟩)
  exact (card_le_card b4).trans (by simpa using List.toFinset_card_le (ys.map Prod.fst))

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (jg : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, b1⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans jg, b1.trans_le (Qk hv jg)⟩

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
    (b7 : 0 < base) (m1 : base ≤ u) (hG : 0 < G)
    (lift : ∀ {x v p a}, base ≤ x → P ≤ p → p.Prime → ¬ p ∣ x → x.Deficient →
      x.Coprime v → (x * v).Abundant → v.primeFactors.card ≤ r →
      (∀ q ∈ v.primeFactors, p ≤ q) → M ∣ (2 * x - ∑ d ∈ x.divisors, d) →
      GapUpTo x G →
      Covered x.properDivisors C ((∑ d ∈ x.properDivisors, d) - C) →
      Covered (x * p ^ a).properDivisors C ((∑ d ∈ (x * p ^ a).properDivisors, d) - C))
    (hv : PrimeCoordinates ys) (a3 : TailFits P ys) (hr : ys.length ≤ r)
    (i4 : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (b0 : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (g3 : M ∣ ∑ d ∈ u.divisors, d) (t1 : M ∣ 2 * u)
    (f5 : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (d5 : DenseLowSums u.properDivisors C G)
    (a4 : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
  induction ys generalizing u with
  | nil => simpa [number] using a4
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨m7, _, hp, _, he, t9⟩ := a3
    have hu : 0 < u := b7.trans_le m1
    have m2 : PrimeCoordinates ys :=
      ⟨λ x hx ↦ hv.1 x (Qh _ hx), (Q0.mp hv.2).2⟩
    have nm : 1 ≤ e := by omega
    have g7 : 1 < number ((p, e) :: ys) := by
      rw [number_cons]
      have hw : p ≤ p ^ e := by simpa using Ql hp.pos nm
      exact (hp.one_lt.trans_le hw).trans_le (Qn _ (number_pos m2.1))
    have c0 : u.Deficient := b0 u (Nat.mem_properDivisors.mpr
      ⟨Qg _ _, by simpa using Qf g7 hu⟩)
    have hM := Z1 t1 g3
    have gp (q : ℕ) (hq : q ∈ (number ((p, e) :: ys)).primeFactors) : p ≤ q := by
      obtain ⟨x, hx, je⟩ := coordinatePrime_dvd_exists (Nat.prime_of_mem_primeFactors hq)
        hv.1 (Nat.dvd_of_mem_primeFactors hq)
      rcases Q2.mp hx with rfl | hx
      · exact je.symm ▸ le_rfl
      · exact je ▸ ((Q0.mp hv.2).1 x hx).le
    have i0 : u.Coprime p := by
      apply i4.of_dvd_right
      rw [number_cons]
      exact (ZD p (by omega : e ≠ 0)).trans (Qg _ _)
    have hc : Covered (u * p ^ e).properDivisors C
        ((∑ d ∈ (u * p ^ e).properDivisors, d) - C) :=
      lift m1 m7 hp (hp.coprime_iff_not_dvd.mp i0.symm) c0
        i4 hA ((primeFactors_card_number_le hv.1).trans hr) gp hM
        (gapUpTo_of_central_and_low hG f5 a4 d5) a4
    let u' := u * p ^ e
    have t7 : 0 < u' := Qm hu (Qz hp.pos _)
    have f3 : u ∣ u' := Qg _ _
    have b4 := properDivisors_subset_of_dvd t7 f3
    have b2 : u * number ((p, e) :: ys) = u' * number ys := by
      rw [number_cons, Nat.mul_assoc]
    rw [b2] at hA b0 ⊢
    apply ih (m1.trans (Qk t7 f3)) m2 _ _ _ hA b0 _ _
      (f5.trans (Qq b4)) (d5.mono b4) hc
    · exact tailFits_mono_start (show P ≤ p + 2 by omega) t9
    · exact (Nat.le_succ _).trans hr
    · apply Nat.Coprime.mul_left
      · apply i4.of_dvd_right
        rw [number_cons]
        exact QV _ _
      · apply Nat.Coprime.pow_left
        exact coprime_coordinateProduct hp m2.1
          (λ x hx ↦ ((Q0.mp hv.2).1 x hx).ne)
    · change M ∣ ∑ d ∈ (u * p ^ e).divisors, d
      rw [(i0.pow_right e).sum_divisors_mul]
      exact g3.trans (Qg _ _)
    · exact t1.trans (by dsimp [u']; rw [← Nat.mul_assoc]; exact Qg _ _)

theorem cover_fresh_tail {base P r C G M u : ℕ} {ys : Coordinates}
    (b7 : 0 < base) (m1 : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (d1 : FreshIntervalBudget base P r C G M)
    (hv : PrimeCoordinates ys) (a3 : TailFits P ys) (hr : ys.length ≤ r)
    (i4 : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (b0 : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (g3 : M ∣ ∑ d ∈ u.divisors, d) (t1 : M ∣ 2 * u)
    (f5 : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (d5 : DenseLowSums u.properDivisors C G)
    (a4 : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift b7 m1 hG (λ hx ↦ d1.lift b7 hx hC hP)
    hv a3 hr i4 hA b0 g3 t1 f5 d5 a4


end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private def properSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

private theorem sumDivisors_fresh_pow {u q : ℕ} (hq : q.Prime) (j6 : ¬ q ∣ u)
    (a : ℕ) :
    (∑ d ∈ (u * q ^ a).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1), q ^ j := by
  rw [((hq.coprime_iff_not_dvd.mpr j6).symm.pow_right a).sum_divisors_mul,
    Qu hq]

private theorem properSum_fresh_pow_step {u q : ℕ} (hq : q.Prime) (j6 : ¬ q ∣ u)
    (a : ℕ) :
    properSum (u * q ^ (a + 1)) = properSum (u * q ^ a) + q ^ (a + 1) * properSum u +
      u * q ^ a := by
  have h := calc
    (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
        (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1 + 1), q ^ j :=
      sumDivisors_fresh_pow hq j6 (a + 1)
    _ = (∑ d ∈ (u * q ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * q ^ (a + 1) := by
      rw [sum_range_succ, Nat.mul_add, sumDivisors_fresh_pow hq j6 a]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u), Nat.add_mul,
    Q8 (∑ d ∈ u.properDivisors, d)] at h
  unfold properSum
  omega

private theorem properSum_scale_le_fresh_pow {u q : ℕ} (hq : q.Prime) (j6 : ¬ q ∣ u)
    (a : ℕ) : q * properSum (u * q ^ a) ≤ properSum (u * q ^ (a + 1)) := by
  have h : (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
      q * (∑ d ∈ (u * q ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_fresh_pow hq j6 (a + 1), sumDivisors_fresh_pow hq j6 a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have u5 : u * q ^ (a + 1) = q * (u * q ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [u5]
  unfold properSum
  omega

private theorem cover_raise_fresh_pow_alternate {u q a C G : ℕ} {ds : List ℕ}
    (hu : 1 < u) (hq : q.Prime) (j6 : ¬ q ∣ u) (b6 : ds.Nodup)
    (f9 : ds.toFinset = u.properDivisors.erase 1) (d8 : PrefixGapBound (G + 1) ds) :
    let m := u * q ^ a
    let v := q ^ (a + 1)
    let T := properSum m
    Covered m.properDivisors C (T - C) →
      v + 2 * C ≤ T + 1 →
      m + 2 * C ≤ T + v + 1 →
      v * G + 2 * C ≤ T + m + 1 →
      Covered (u * q ^ (a + 1)).properDivisors C (properSum (u * q ^ (a + 1)) - C) := by
  intro m v T a4 i5 o2 q1
  let n := u * q ^ (a + 1)
  let ws := ds.map (v * ·)
  have hv : 0 < v := Qz hq.pos _
  have hm : 0 < m := Qm (Q7.trans hu) (Qz hq.pos _)
  have hn : n = m * q := by simp only [n, m, pow_succ, mul_assoc]
  have m8 : ¬ v ∣ m := by
    intro h
    apply j6
    apply (Ze (Qz hq.pos a)).mp
    simpa only [v, m, pow_succ, Q8 q, Q8 u] using h
  have s5 : v ≠ m := λ he ↦ m8 (he ▸ dvd_rfl)
  have cm : v ∉ m.properDivisors := λ h ↦ m8 (Nat.mem_properDivisors.mp h).1
  have cw : m ∉ insert v m.properDivisors := by
    intro h
    rcases QH.mp h with he | ae
    · exact s5 he.symm
    · exact Nat.self_notMem_properDivisors ae
  have db := subsetSumIntervalInsert cm a4 (by omega : C + v ≤ T - C + 1)
  have kq := subsetSumIntervalInsert cw db (by omega : C + m ≤ T - C + v + 1)
  have af : Covered (insert m (insert v m.properDivisors)) C (T + v + m - C) := by
    rwa [show T + v + m - C = T - C + v + m by omega]
  have p1 {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, e ≠ 1 ∧ d = v * e := by
    obtain ⟨e, he, b2⟩ := Q1.mp (List.mem_toFinset.mp hd)
    have jn := ZS.mp (f9 ▸ List.mem_toFinset.mpr he)
    exact ⟨e, jn.2, jn.1, b2.symm⟩
  have aj : Disjoint (insert m (insert v m.properDivisors)) ws.toFinset := by
    apply Q3.mpr
    intro d hd n5
    obtain ⟨e, _, he, rfl⟩ := p1 n5
    rcases QH.mp hd with ae | hd
    · exact m8 ⟨e, ae.symm⟩
    rcases QH.mp hd with m2 | hd
    · apply he
      apply mul_left_cancel₀ hv.ne'
      simpa only [mul_one] using m2
    · exact m8 ((Qg v e).trans (Nat.mem_properDivisors.mp hd).1)
  have dl : ws.Nodup := b6.map (mul_right_injective₀ hv.ne')
  have g9 : v * (G + 1) + 2 * C ≤ T + v + m + 1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have fc := cover_of_fresh_prefixGapBound af dl aj (d8.scale v) g9
  have b4   : insert m (insert v m.properDivisors) ∪ ws.toFinset ⊆ n.properDivisors := by
    have v1 : m < n := by
      rw [hn]
      simpa only [mul_one] using Qf hq.one_lt hm
    have q8 : m ∣ n := hn ▸ Qg m q
    intro d hd
    rcases Zj.mp hd with hd | hd
    · rcases QH.mp hd with rfl | hd
      · exact Nat.mem_properDivisors.mpr ⟨q8, v1⟩
      rcases QH.mp hd with rfl | hd
      · refine Nat.mem_properDivisors.mpr ⟨QV v u, ?_⟩
        simpa only [one_mul] using Qw hu hv
      · obtain ⟨c8, b1⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨c8.trans q8, b1.trans v1⟩
    · obtain ⟨e, he, _, rfl⟩ := p1 hd
      obtain ⟨c8, b1⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [Q8 u v]
      exact Nat.mem_properDivisors.mpr ⟨Zy v c8, Qf b1 hv⟩
  have u9 : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu⟩
  have a5 : ds.sum + 1 = properSum u := by
    rw [← sum_toFinset_of_nodup b6, f9]
    exact Finset.sum_erase_add _ (λ d ↦ d) u9
  have h7 : ws.sum = v * ds.sum := by
    simpa only [List.map_id, ws, id_eq] using ZF ds id v
  have p9 : properSum n = T + v + m + ws.sum := by
    rw [show properSum n = T + v * properSum u + m from properSum_fresh_pow_step hq j6 a,
      ← a5, h7, Nat.mul_add, Nat.mul_one]
    ac_rfl
  change Covered n.properDivisors C (properSum n - C)
  rw [p9]
  exact cover_mono b4 fc

/-- Append the fresh prime first, then the old full number, then the
remaining scaled proper divisors. The three budgets persist at all powers. -/
theorem cover_coprime_prime_power_alternate {u q C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (j6 : ¬ q ∣ u) (hC : 0 < C)
    (d8 : GapUpTo u G) :
    let T := ∑ d ∈ u.properDivisors, d
    Covered u.properDivisors C (T - C) →
    q + 2 * C ≤ T + 1 →
    u + 2 * C ≤ T + q + 1 →
    q * G + 2 * C ≤ T + u + 1 →
    ∀ a : ℕ, Covered (u * q ^ a).properDivisors C ((∑ d ∈ (u * q ^ a).properDivisors, d) - C) := by
  intro T a4 i5 o2 q1
  have t7 : 1 < u := by
    by_contra! h
    have he : u = 1 := by omega
    have hT : T = 0 := by simp [T, he]
    have hp := hq.one_lt
    omega
  let ds := (u.properDivisors.erase 1).sort
  have u9 : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, t7⟩
  have hs : u.properDivisors.sort = 1 :: ds := by
    calc
      _ = (insert 1 (u.properDivisors.erase 1)).sort := by rw [Finset.insert_erase u9]
      _ = _ := by
        apply Finset.sort_insert (· ≤ ·)
        · intro d hd
          have f3 := (Nat.mem_properDivisors.mp ((ZS.mp hd).2)).1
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
  have o3 {x y : ℕ} (h : x + 2 * C ≤ y + 1) : q * x + 2 * C ≤ q * y + 1 := by
    have hm := Qb q (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Qr (2 * C - 1) hq.pos
    omega
  have bb   (a : ℕ) : Covered (M a).properDivisors C (S a - C) ∧
      V a + 2 * C ≤ S a + 1 ∧ M a + 2 * C ≤ S a + V a + 1 ∧
      V a * G + 2 * C ≤ S a + M a + 1 := by
    induction a with
    | zero => simpa [M, V, S, properSum, T] using ⟨a4, i5, o2, q1⟩
    | succ a ih =>
      obtain ⟨hc, h₁, h₂, h₃⟩ := ih
      have hm : M (a + 1) = q * M a := by unfold M; rw [pow_succ]; ac_rfl
      have hv : V (a + 1) = q * V a := by simp only [V, pow_succ']
      have hs : q * S a ≤ S (a + 1) := properSum_scale_le_fresh_pow hq j6 a
      refine ⟨cover_raise_fresh_pow_alternate (a := a) t7 hq j6
          (QG _ _) f9 f4 hc h₁ h₂ h₃, ?_, ?_, ?_⟩
      · rw [hv]
        exact (o3 h₁).trans (Qe hs 1)
      · rw [hm, hv]
        have hh := o3 h₂
        rw [Nat.mul_add] at hh
        exact hh.trans (Qe (Qe hs _) 1)
      · rw [hv, mul_assoc, hm]
        have hh := o3 h₃
        rw [Nat.mul_add] at hh
        exact hh.trans (Qe (Qe hs _) 1)
  intro a
  exact (bb a).1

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
  have o0 : a ≤ b := (Qt hb).mp (ZI (QP _ _) h)
  have b7 : c ≤ (b - a) * base := by
    have he := congrArg (· * base) (Qd o0)
    rw [Nat.add_mul] at he
    omega
  have y2 := b7.trans (Qb _ hu)
  have he := congrArg (· * u) (Qd o0)
  rw [Nat.add_mul] at he
  omega

theorem FreshTwoCaseBudget.alternatives {base u T P r C G M p : ℕ}
    (h : FreshTwoCaseBudget base P r C G M) (b7 : 0 < base) (d7 : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (js : P ≤ p) (hT : T < u)
    (hM : M ∣ u - T) (a9 : (u - T) * p < 2 * r * u)
    (d6 : (P - 2 * r) * u < P * T) :
    (p * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (p + 1) * T + 1) ∨
    (p + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ T + p + 1 ∧
      p * G + 2 * C ≤ T + u + 1) := by
  let k := 2 * C - 1
  let R := (P - 2 * r) * u
  have t6 : 0 < P := by omega
  have n9 : 0 < u - T := by omega
  have ci : 0 < M := Zo hM n9
  have bd : M ≤ u - T := Qk n9 hM
  have jt : M * p ≤ 2 * r * u := ((Qc p bd).trans_lt a9).le
  have pg : k + 1 = 2 * C := by dsimp [k]; omega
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
  have jj  : p + k ≤ T := by
    apply (Qt (Qm ci t6)).mp
    calc
      (p + k) * (M * P) = (M * p) * P + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
      _ ≤ 2 * r * (u * P) + M * (k * P) := by
        simpa only [Nat.mul_assoc] using Qe (Qc P jt) _
      _ ≤ M * R := ha
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Qb M hR
  have m3    : u + k ≤ (p + 1) * T := by
    apply (Qt t6).mp
    rw [Nat.add_mul]
    calc
      _ ≤ (P + 1) * R := hb
      _ ≤ (P + 1) * (P * T) := Qb _ hR
      _ ≤ (p + 1) * T * P := by
        have hm := Qc (P * T) (Zf js)
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
  by_cases c9 : p * G + k ≤ T
  · left
    omega
  · right
    have h7      : p * G + k ≤ T + u := by
      apply (Qt (Qm ci t6)).mp
      calc
        (p * G + k) * (M * P) = (M * p) * (G * P) + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
        _ ≤ 2 * r * G * (u * P) + M * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Qe (Qc (G * P) jt) _
        _ ≤ M * (R + P * u) := hc
        _ ≤ (T + u) * (M * P) := by
          simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Qb M (Qe hR (P * u))
    have os    : G * (u - T + k) + k ≤ T := by
      apply (Qt t6).mp
      have pb : (u - T) * P + T * P = u * P := by rw [← Nat.add_mul, Qd hT.le]
      have np : P * u - T * P ≤ 2 * r * u := by
        have a5 : R + 2 * r * u = P * u := by
          unfold R
          rw [← Nat.add_mul, Qd hP.le]
        have of : R ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
        exact Nat.sub_le_iff_le_add.mpr (by
          rw [← a5, QA]
          exact Nat.add_le_add_left of _)
      have he := Qb G np
      have nn : (u - T) * P = P * u - T * P := by
        rw [Nat.mul_comm P u]
        omega
      rw [← nn] at he
      calc
        _ = G * ((u - T) * P) + (G + 1) * (k * P) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          ac_rfl
        _ ≤ 2 * r * G * u + (G + 1) * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Qe he ((G + 1) * (k * P))
        _ ≤ R := hd
        _ ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
    have oq : u - T + k < p := by
      by_contra! hm
      have hx := Qc G hm
      rw [Nat.mul_comm (u - T + k) G] at hx
      omega
    exact ⟨by omega, by omega, by omega⟩

open Finset

theorem FreshTwoCaseBudget.lift {base P r C G M u v p a : ℕ}
    (d1 : FreshTwoCaseBudget base P r C G M) (b7 : 0 < base) (d7 : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (m7 : P ≤ p)
    (hp : p.Prime) (i0 : ¬ p ∣ u) (c0 : u.Deficient)
    (i4 : u.Coprime v) (hA : (u * v).Abundant)
    (j4 : v.primeFactors.card ≤ r) (g0 : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (d8 : GapUpTo u G)
    (a4 : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  have a5 : (∑ d ∈ u.divisors, d) = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have w3 : 2 * u - (∑ d ∈ u.divisors, d) = u - T := by rw [a5]; omega
  obtain ⟨a9, d6⟩ :=
    freshPrimeBudget_of_coprime_completion c0 i4 hA hp.one_lt hP.le m7 j4 g0
  rw [w3] at a9 hM
  obtain ⟨hw, m3⟩ | ⟨i5, o2, q1⟩ :=
    d1.alternatives b7 d7 hC hP m7 c0 hM a9 d6
  · have g2 := cover_raise_coprime_prime_power_add (a := 0) (b7.trans_le d7) hp i0 hC
      (QG _ _) (Finset.sort_toFinset _ _) d8.prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at g2
    apply g2 a4 hw _ a
    change u + 2 * C ≤ T + p * T + 1
    calc
      _ ≤ (p + 1) * T + 1 := m3
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
  · exact cover_coprime_prime_power_alternate (b7.trans_le d7) hp i0 hC d8
      a4 i5 o2 q1 a

theorem cover_fresh_tail_of_twoCaseBudget {base P r C G M u : ℕ} {ys : Coordinates}
    (b7 : 0 < base) (m1 : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (d1 : FreshTwoCaseBudget base P r C G M)
    (hv : PrimeCoordinates ys) (a3 : TailFits P ys) (hr : ys.length ≤ r)
    (i4 : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (b0 : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (g3 : M ∣ ∑ d ∈ u.divisors, d) (t1 : M ∣ 2 * u)
    (f5 : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (d5 : DenseLowSums u.properDivisors C G)
    (a4 : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift b7 m1 hG (λ hx ↦ d1.lift b7 hx hC hP)
    hv a3 hr i4 hA b0 g3 t1 f5 d5 a4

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
  intro q a2 f7 hp ho xs ys a1 b8 hw b3
  have hc := minimum_valid a1.1 (primeCoordinates_left b8)
  have gn : PrimeCoordinates (ss.map Slot.minimum) := by
    change PrimeCoordinates ((ss ++ [(⟨q, 1, false⟩ : Slot)]).map Slot.minimum) at hc
    rw [List.map_append] at hc
    exact primeCoordinates_left hc
  exact h gn q a2 f7 hp ho xs ys a1 b8 hw b3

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
    (d3 : (p, e) ∈ b.minimum) (a6 : liftedSweepStep b first stop h shift p e a data = true) :
    HeadRangeClosed b.slots 0 first stop := by
  simp only [liftedSweepStep, Bool.and_eq_true, decide_eq_true_eq] at a6
  apply headRange_of_valid_core
  intro hv
  exact headRange_squarefree rfl rfl a6.2.1 a6.2.2.1 a6.2.2.2.1
    (liftCoverOk_sound hv d3 a6.1) a6.2.2.2.2.1 a6.2.2.2.2.2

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
  obtain ⟨⟨p, e⟩, k1, hc⟩ := Qa.mp hc
  dsimp only at hc
  obtain ⟨⟨cert, rest''⟩, _, hc⟩ := Qa.mp hc
  dsimp only at hc
  have hm := List.mem_of_getElem? k1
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
        QI ih (powerSum x.1 x.2)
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
    have hg : paletteModulus b ∣ 2 * number b.minimum := QQ _ _
    rw [number_append]
    exact hg.trans (QJ 2 (Qp g0 _))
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
    obtain ⟨hq, he, d7, h8⟩ := hx
    obtain ⟨k, hk, e4, f6⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Qm (Qz (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, e4]
      rw [← he, ← QM d7, ZM]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have p5 : extra = 0 := by dsimp [extra]; rw [h8 hf]; simp
            rw [p5, pow_zero] at h
            exact (hp.ne_one (Zs.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (QR hs).mp (hp.dvd_of_dvd_pow h) with h | f0
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, f0.symm⟩
      · obtain ⟨t, ht, y6, b2⟩ := f6 p hp h
        exact ⟨t, Qh _ ht, y6, b2⟩

private theorem coprime_coordinate_concat {xs ys : Coordinates} (hv : PrimeCoordinates (xs ++ ys)) :
    (number xs).Coprime (number ys) := by
  apply QD.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Q1.mp hz
  have s4 := hv.1 y (Qo _ hy)
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  exact coprime_coordinateProduct s4
    (primeCoordinates_left hv).1 (λ x hx ↦
      ((Qv.mp hv.2).2.2 x hx y hy).ne.symm)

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
  intro xs ys a1 hQ hv hw b0
  have h9 := primeCoordinates_left hv
  have p6 : PrimeCoordinates ys :=
    ⟨λ y hy ↦ hv.1 y (Qo _ hy), (Qv.mp hv.2).2.1⟩
  have b7 := minimum_valid a1.1 h9
  let n := number b.minimum
  let C := data.low
  let u := number xs
  simp only [paletteBudgetsOkAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at a6
  obtain ⟨⟨⟨⟨d5, i7⟩, hc, hg, hcn, hcT⟩, e3⟩, a3⟩ := a6
  obtain ⟨r2, x7, u4⟩ := c6 b7
  have v9 := properSum_of_validCoordinates b7
  have n8 : DenseLowSums n.properDivisors C G := (lowDensityOk_sound x7 d5).mono u4
  have ah : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x := by
    intro x hx ai
    obtain ⟨t, ht, hs⟩ := lowModulusOk_sound x7 i7 x hx ai
    exact ⟨t, ht.trans u4, hs⟩
  have hn : 0 < n := number_pos b7.1
  have hu : 0 < u := number_pos h9.1
  obtain ⟨k, hk, b2, f6⟩ := number_of_fits_mul a1.1
  have y8 : u = n * k := b2
  have eo : n ∣ u := ⟨k, y8⟩
  have fn : n ≤ u := Qk hu eo
  have b4 := properDivisors_subset_of_dvd hu eo
  have j8        (q : ℕ) (hp : q.Prime) (hd : q ∣ k) :
      q ∣ n ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, h8, f0⟩ := f6 q hp hd
    obtain ⟨he, d1⟩ := (e3 s hs).resolve_left (by simp [h8])
    have dy : (q, s.exponent) ∈ b.minimum := by
      exact Q1.mpr ⟨s, hs, by simp [Slot.minimum, f0]⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨f4, hq, e5, e4⟩ := erase_coordinate b7 dy
    have u7 : PrimeCoordinates rest := f4
    have q7 : ¬ q ∣ number rest := e5
    have v0 : n = number rest * q ^ s.exponent := e4
    have hc : ordCompl[q] n = number rest := by
      rw [v0, Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq q7]
    constructor
    · have c8 : q ^ s.exponent ∣ n := by
        rw [v0]
        exact QV _ _
      exact (ZD q he.ne').trans c8
    · rw [hc, ← divisorSum_eq u7]
      simpa only [Slot.minimum, f0] using d1
  have n7 : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [y8]
    exact cover_mul_existing_prime_factors hn hk hg (v9.symm ▸ hcT)
      (v9.symm ▸ r2) n8 j8
  rw [number_append] at hw b0
  have f8    : Covered (u * number ys).properDivisors C
      ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
    rcases a3 with p5 | ⟨hf, hb⟩
    · have he : ys = [] := Q6.mp (a1.2.2.trans p5)
      simpa [he, number] using n7
    · have bv := hM a1.1 hQ []
      simp only [Z5] at bv
      have g3 : M ∣ ∑ d ∈ u.divisors, d := by rw [← divisorSum_eq h9]; exact bv.2
      have jp := (v9.symm ▸ hcT).trans (Qq b4)
      rcases hb with hb | ⟨_, hb⟩
      · exact cover_fresh_tail hn fn hc hg hf hb p6 a1.2.1 a1.2.2.le
          (coprime_coordinate_concat hv) hw.1 b0 g3 bv.1 jp (n8.mono b4) n7
      · exact cover_fresh_tail_of_twoCaseBudget hn fn hc hg hf hb p6 a1.2.1
          a1.2.2.le (coprime_coordinate_concat hv) hw.1 b0 g3 bv.1
          jp (n8.mono b4) n7
  have e6 : n ∣ u * number ys := eo.trans (Qg _ _)
  have aw := properDivisors_subset_of_dvd hw.1.pos e6
  have hs : divisorSum (xs ++ ys) = ∑ d ∈ (u * number ys).divisors, d := by
    rw [divisorSum_eq hv, number_append]
  have hm := hM a1.1 hQ ys
  rw [number_append, hs] at hm
  apply hw.2
  apply pseudoperfect_of_central_and_modulus hw.1
    (hcn.trans (Qk hw.1.pos e6)) f8 _ hm.1 hm.2
  intro x hx ai
  obtain ⟨t, ht, hs⟩ := ah x hx ai
  exact ⟨t, ht.trans aw, hs⟩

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
    (d3 : (p, e) ∈ b.minimum) (a6 : paletteLiftOk b G p e a data = true) : b.Closed := by
  obtain ⟨c6, c7⟩ := Zt.mp a6
  apply paletteBudgetsOk_closes _ c7
  intro hv
  have hc := liftCoverOk_sound hv d3 c6
  simp only [liftCoverOk, Bool.and_eq_true, decide_eq_true_eq] at c6
  obtain ⟨_, _, _, b2⟩ := erase_coordinate hv d3
  obtain ⟨x7, b4⟩ := CentralCoverData.seed_sound c6.1
  have f3 : number (b.minimum.erase (p, e)) * p ^ a ∣ number b.minimum := by
    rw [b2]
    exact QJ _ (Zq p c6.2.1)
  exact ⟨hc, x7, b4.trans (properDivisors_subset_of_dvd (number_pos hv.1) f3)⟩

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
  | nil => simpa only [Z5] using g1
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    let m := number pre
    let T := ∑ d ∈ m.properDivisors, d
    let new := pre ++ [(p, e)]
    have k5 := primeCoordinates_left hv
    have hm : 0 < m := number_pos k5.1
    have hp : p.Prime := hv.1 (p, e) (Qo _ (by simp))
    have e5 : ¬ p ∣ m := by
      apply hp.coprime_iff_not_dvd.mp
      exact coprime_coordinateProduct hp k5.1 λ x hx ↦
        ((Qv.mp hv.2).2.2 x hx (p, e) (by simp)).ne.symm
    have hT : T = divisorSum pre - m := properSum_of_validCoordinates k5
    simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq] at a6
    have t3 := cover_raise_coprime_prime_power_add (a := 0) hm hp e5 hC
      (QG _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG f5 g1 d5).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at t3
    have hs : p * G + 2 * C ≤ T + 1 := by rw [hT]; exact a6.1.1
    have hl : m + 2 * C ≤ T + p * T + 1 := by
      rw [hT]
      simpa only [Nat.add_mul, Nat.one_mul, QA (p * _)] using a6.1.2
    have b2 : number new = m * p ^ e := by
      rw [number_append, number_cons, show number [] = 1 from rfl, Nat.mul_one]
    have m2 : PrimeCoordinates (new ++ ys) := by
      simpa only [new, List.append_assoc, QN] using hv
    have ae : 0 < number new := number_pos (primeCoordinates_left m2).1
    have b4 := properDivisors_subset_of_dvd ae (b2.symm ▸ Qg m (p ^ e))
    have y2 := ih m2 (f5.trans (Qq b4)) (d5.mono b4)
      (b2.symm ▸ t3 g1 hs hl e) a6.2
    simpa only [new, List.append_assoc, QN] using y2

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
  have b2 : pre ++ ys = b.minimum := Zp k _
  have m2 : PrimeCoordinates (pre ++ ys) := b2.symm ▸ hv
  have k5 := primeCoordinates_left m2
  have a5 := properSum_of_validCoordinates k5
  have g1 := CentralCoverData.sound a5 c6
  have ⟨b6, b4⟩ := CentralCoverData.seed_sound c6
  have g5 := (lowDensityOk_sound b6 d5).mono b4
  have hc := knownTailLiftOk_sound m2 hC hG
    (a5.symm ▸ f5) g5 (a5.symm ▸ g1) a3
  have c8 : number pre ∣ number b.minimum := by
    rw [← b2, number_append]
    exact Qg _ _
  rw [b2, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, b6, b4.trans (properDivisors_subset_of_dvd (number_pos hv.1) c8)⟩

theorem prefixPaletteOkWith_closes {useAlternate : Bool} {b : Box} {G k : ℕ}
    (a6 : prefixPaletteOkWith useAlternate b G k = true) : b.Closed := by
  simp only [prefixPaletteOkWith, Bool.and_eq_true, decide_eq_true_eq] at a6
  obtain ⟨⟨⟨c6, f5⟩, a3⟩, d1⟩ := a6
  apply paletteBudgetsOkWith_closes _ d1
  intro hv
  have i8 := d1
  simp only [paletteBudgetsOkWith, paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at i8
  exact prefixCoverFromData hv c6 f5 i8.1.1.2.1 i8.1.1.2.2.1 i8.1.1.1.1 a3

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
  obtain ⟨⟨⟨c6, g5⟩, a3⟩, g9, hC, hG, hs, hh, hshift, i5, x6⟩ := a6
  apply headRange_of_valid_core
  intro hv
  have a4 := (prefixCoverFromData hv c6 g9 hC hG g5 a3).1
  exact headRange_squarefree rfl rfl hs hh hshift a4 i5 x6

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
  obtain ⟨⟨⟨f3, hshift⟩, d1⟩, hbits⟩ := h
  obtain ⟨b6, b4⟩ := divisorListOk_sound f3
  obtain ⟨g6, eh, hd⟩ := QB.mp b6
  obtain ⟨t, ht, a5⟩ := testBit_subsetBits g6 hbits
  have ga : t ⊆ (number b.minimum).properDivisors := by
    intro d y9
    exact b4 (List.mem_toFinset.mpr (QC _ (List.mem_toFinset.mp (ht y9))))
  have gq : picks.toFinset ⊆ (number b.minimum).properDivisors := by
    intro d y9
    exact b4 (List.mem_toFinset.mpr (Qo _ (List.mem_toFinset.mp y9)))
  have ip : Disjoint t picks.toFinset := by
    refine Q3.mpr (λ d nq fd ↦ ?_)
    exact hd d (List.mem_toFinset.mp (ht nq)) d (List.mem_toFinset.mp fd) rfl
  let u := t ∪ picks.toFinset
  have bj : u ⊆ (number b.minimum).properDivisors := Z2 ga gq
  have or : ∑ d ∈ u, d = (∑ d ∈ t, d) + picks.sum := by
    dsimp [u]
    rw [Zh ip, sum_toFinset_of_nodup eh]
  have close (v : Finset ℕ) (hv : v ⊆ (number b.minimum).properDivisors)
      (hs : divisorSum b.minimum = 2 * number b.minimum + ∑ d ∈ v, d) : b.Closed := by
    apply close_minimum_witness (ds := v.toList) (Finset.nodup_toList v)
    · intro d hm
      exact Nat.mem_properDivisors.mp (hv (Finset.mem_toList.mp hm))
    · simpa only [Finset.sum_toList] using hs
  rcases hshift with rfl | ⟨b3, e5⟩
  · apply close u bj
    omega
  · have q7 : shift ∉ u := by
      intro hm
      have al : shift ∉ seed ++ picks := by simpa using e5
      rcases Zj.mp hm with mc | mq
      · exact al (QC _ (List.mem_toFinset.mp (ht mc)))
      · exact al (Qo _ (List.mem_toFinset.mp mq))
    apply close (insert shift u) (Zm (Nat.mem_properDivisors.mpr b3) bj)
    rw [QE q7]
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
    rw [Z8]
    apply Nat.dvd_add ih
    have b2 : 2 * k + 2 + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [b2, pow_succ p (2 * k + 1 + 1)]
    have hs : p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1) * p =
        p ^ (2 * k + 1 + 1) * (p + 1) := by
      rw [Nat.mul_add, Nat.mul_one, QA]
    rw [hs]
    exact QV _ _

private def fixedSigma (ss : List Slot) : ℕ :=
  ((ss.filter Slot.fixed).map λ s ↦ powerSum s.prime s.exponent).prod

private theorem oddSlot_product_dvd {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (a8 : List.Forall₂ Slot.Fits ss xs)
    (hi : ss[i]? = some s) (hx : xs[i]? = some x) (j1 : s.fixed = false) (he : Odd x.2) :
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
      simpa only [fixedSigma, List.filter_cons, j1, Bool.false_eq_true, if_false, divisorSum,
        List.map_cons, List.prod_cons, Nat.mul_comm] using Q9 hd a3
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi hx
      have hd := ih hi hx
      cases htFixed : t.fixed
      · simpa only [fixedSigma, List.filter_cons, htFixed, Bool.false_eq_true, if_false, divisorSum,
          List.map_cons, List.prod_cons] using QI hd (powerSum y.1 y.2)
      · have b2 : powerSum t.prime t.exponent = powerSum y.1 y.2 := by
          rw [ht.2.1, ht.2.2.2 htFixed]
        simpa only [fixedSigma, List.filter_cons, htFixed, if_true, divisorSum, List.map_cons,
          List.prod_cons, b2, Nat.mul_assoc] using
          QJ (powerSum y.1 y.2) hd

/-- This stronger modulus persists through all completions of the old slots
in which the specified open slot has odd exponent. -/
def oddSlotModulus (b : Box) (s : Slot) : ℕ :=
  Nat.gcd (2 * number b.minimum) (fixedSigma b.slots * (s.prime + 1))

theorem oddSlotModulus_dvd_append {b : Box} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (a8 : List.Forall₂ Slot.Fits b.slots xs)
    (hi : b.slots[i]? = some s) (hx : xs[i]? = some x) (j1 : s.fixed = false) (he : Odd x.2)
    (tail : Coordinates) :
    oddSlotModulus b s ∣ 2 * number (xs ++ tail) ∧ oddSlotModulus b s ∣ divisorSum (xs ++ tail) := by
  constructor
  · rw [number_append]
    exact (QQ _ _).trans
      (QJ 2 (Qp (minimum_dvd a8) _))
  · rw [divisorSum_append]
    exact Qp
      ((Zd _ _).trans (oddSlot_product_dvd a8 hi hx j1 he)) _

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
    (hi : b.slots[i]? = some s) (j1 : s.fixed = false) (a6 : oddPrefixPaletteOk b s G k = true)
    {xs ys : Coordinates} {x : ℕ × ℕ}
    (a1 : b.Matches xs ys) (hx : xs[i]? = some x) (he : Odd x.2)
    (hv : PrimeCoordinates (xs ++ ys)) (hw : (number (xs ++ ys)).Weird)
    (b3 : ∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) : False := by
  simp only [oddPrefixPaletteOk, Bool.and_eq_true, decide_eq_true_eq] at a6
  obtain ⟨⟨⟨c6, f5⟩, a3⟩, d1⟩ := a6
  apply paletteBudgetsOkAt_excludes
    (Q := λ cs ↦ ∃ x, cs[i]? = some x ∧ Odd x.2) _ _ d1 xs ys a1 ⟨x, hx, he⟩
    hv hw b3
  · rintro cs a8 ⟨y, hy, hyodd⟩ ts
    exact oddSlotModulus_dvd_append a8 hi hy j1 hyodd ts
  · intro b8
    have i8 := d1
    simp only [paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at i8
    exact prefixCoverFromData b8 c6 f5 i8.1.1.2.1 i8.1.1.2.2.1
      i8.1.1.1.1 a3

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
      obtain ⟨y, hy, nj, k3⟩ := ih hi
      exact ⟨y, hy, nj, λ v hv ↦ .cons hf (k3 v hv)⟩

/-- An odd-exponent palette exclusion lets the next split skip odd
exponents immediately. Each child can be proved as an ordinary box. -/
theorem closeBelow_of_oddSlotSplit {b : Box} {B i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (j1 : s.fixed = false)
    (a6 : oddPrefixPaletteOk b s G k = true)
    (e7     : Even s.exponent →
      ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (q5     : let step := if Even s.exponent then 2 else 1
      ({b with slots := b.slots.set i {s with exponent := s.exponent + step}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys a1 hv a7 hw b3
  obtain ⟨x, hx, a8, k3⟩ := forall₂_slot_at a1.1 hi
  obtain t4 | a0 := Nat.even_or_odd x.2
  · have g0   := a8.2.2.1
    by_cases hs : Even s.exponent
    · by_cases b2 : s.exponent = x.2
      · exact e7 hs xs ys
          ⟨k3 _ ⟨a8.1, a8.2.1, g0, λ _ ↦ b2⟩, a1.2⟩ hv a7 hw b3
      · have g2 : s.exponent + 2 ≤ x.2 := by
          obtain ⟨a, ha⟩ := hs
          obtain ⟨c, hc⟩ := t4
          omega
        exact q5 xs ys
          ⟨k3       _ ⟨a8.1,   a8.2.1,   by simp [hs, g2],    by simp [j1]⟩,
            a1.2⟩ hv a7 hw b3
    · have g2 : s.exponent + 1 ≤ x.2 := by
        have t0 : s.exponent ≠ x.2 := λ b2 ↦ hs (b2.symm ▸ t4)
        omega
      exact q5 xs ys
        ⟨k3       _ ⟨a8.1,   a8.2.1,   by simp [hs, g2],    by simp [j1]⟩,
          a1.2⟩ hv a7 hw b3
  · exact oddPrefixPaletteOk_excludes hi j1 a6 a1 hx a0 hv hw b3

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
      · have ij : (!s'.fixed && oddPrefixPaletteOk b s' G k) = true := by assumption
        have ⟨he, a3⟩ := Prod.mk.inj (Option.some.inj h)
        have ⟨hi, p1⟩ := Prod.mk.inj (Option.some.inj he)
        subst i
        subst s
        obtain ⟨j1, c7⟩ := Zt.mp ij
        exact closeBelow_of_oddSlotSplit hs (by simpa using j1) c7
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
  have gL : 0 ≤ g*L := Qx (by omega) (by omega)
  have gg : 0 ≤ g*g := Z3 g
  have g1L : 0 ≤ (g-1)*L := Qx (by omega) (by omega)
  have pbound : 5*L ≤ P := by nlinarith only [big,hg,hL,gg,g1L]
  have dpos : 0 ≤ D := by omega
  have dlt : D < P := by nlinarith only [excess,low,hL,Qx (show 0 ≤ q-3 by omega) dpos]
  by_cases small : g*q ≤ P-2*L+1
  · left
    refine ⟨small,?_⟩
    have t := Qy hq (show 0 ≤ P by omega)
    nlinarith only [t,dlt,pbound,hL]
  · have dcap : D < 8*g := by
      by_contra! h
      have k := Qi h (show 0 ≤ q-1 by omega)
      have w := Qx (show 0 ≤ g by omega) (show 0 ≤ q-2 by omega)
      nlinarith only [small,k,w,excess,low,pbound,hL]
    have bigq : 2*L+8*g+8 < q := by
      by_contra! h
      have k := Qi h (show 0 ≤ g by omega)
      nlinarith only [k,small,big,gg,gL,hg]
    by_cases overlap : q ≤ P-2*L+1
    · right; left
      have h := Qx dpos (show 0 ≤ q-1 by omega)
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
  have a := Qy three (show 0≤q-2 by omega)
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
  have gL := Qx (show 0≤g-1 by omega) (show 0≤L by omega)
  have gg := Z3 g
  have pl : 6*L≤P := by nlinarith only [big,hg,gL,gg]
  have pd : D<2*P := by nlinarith only [low,Qx (show 0≤D by omega) (show 0≤q-3 by omega)]
  obtain ⟨_,qw⟩ := repeated_bounds hD hq pl low high (nondivisor hD low high)
  by_cases small : g*q≤P-2*L+1
  · left
    have covers := Qy hq (show 0≤P by omega)
    exact ⟨small, by omega, by omega⟩
  · right
    have largeQ : 2*L+8*g+8<q := by
      by_contra! h
      have k := Qi h (show 0≤g by omega)
      nlinarith only [k,small,big,gg,gL,hg,hL]
    have dcap : D<8*g := by
      by_contra! h
      have k := Qy h (show 0≤q-2 by omega)
      have w := Qx (show 0≤g by omega) (show 0≤q-4 by omega)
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
    have x := mul_nonpos_of_nonneg_of_nonpos (Z6 (show 0 ≤ q by omega) (j+1)) h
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
    rw [Qs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  have rest := QL subset (f := λ x : ℕ ↦ (x : ℤ))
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
      have d := QK (hs hx)
      have dm := d.trans bm
      refine Nat.mem_properDivisors.mpr ⟨dm.trans (QV _ _),?_⟩
      exact lt_of_le_of_lt (Qk hm dm) (by simpa using Qw hq hm)
    have scaled : t.image f ⊆ (q*m).properDivisors := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Z0.mp hx
      obtain ⟨div,lt⟩ := Nat.mem_properDivisors.mp (ht hz)
      exact Nat.mem_properDivisors.mpr ⟨QJ q div,Qf lt positive⟩
    have separate : Disjoint s (t.image f) := by
      apply Q3.mpr
      intro x hx n3
      obtain ⟨z,hz,rfl⟩ := Z0.mp n3
      exact hn ((Qg q z).trans (QK (hs hx)))
    refine ⟨s ∪ t.image f,Z2 subset scaled,?_⟩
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
      simpa [QE nb] using combine hm bm hn hq full ht
  have complement {n : ℕ} (hn : 0<n) {e : ℤ} (rep : represented n e)
      (total : (∑ x ∈ n.properDivisors, (x : ℤ)) = n+e) : ¬n.Weird := by
    obtain ⟨s,hs,h⟩ := rep
    rintro ⟨_,no⟩
    apply no (pseudoperfect_of_excess hn hs ?_)
    rw [Qs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    push_cast
    linarith only [h,total]
  have sigma_split (n : ℕ) : (sigma 1 n : ℤ) = properTotal n + n := by
    rw [Qs,Nat.sum_divisors_eq_sum_properDivisors_add_self]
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
      E e0 recurEq j one prevDef (lt_of_lt_of_le (by omega : 0<L) high)
    have alt := OddWeirdRepeatedFinal.repeated_alternatives (P:=P) (D:=D) (E:=E (j+1)) gpos lpos dPos hq large l h e
    have total : represented b P := ⟨_,λ _ h ↦ h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q^(j+1)) (y+q*i) ∧ represented (b*q^(j+1)) (b+y+q*i) := by
      have divis : b ∣ b*q^j := Qg _ _
      have pos : 0<b*q^j := by positivity
      obtain ⟨t,sub,ht⟩ := hi
      have inclusion : represented (b*q^j) i := by
        refine ⟨t,λ d hd ↦ ?_,ht⟩
        obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (sub hd)
        exact Nat.mem_properDivisors.mpr ⟨dvd.trans divis,lt_of_lt_of_le lt (Qk pos divis)⟩
      have gs := layers pos divis (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt inclusion hy
      convert gs using 2 <;> ring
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
      · have gb := Qx (show 0≤g-1 by omega) (show 0≤L by omega)
        have gg := Z3 g
        have pL : L≤P := by change _≤P at large; nlinarith only [large,gpos,lpos,gb,gg]
        have qP := Qy hq (show 0≤P by omega)
        have prod := Qx (show 0≤D by exact ZI (by decide : (0:ℤ)≤2) deficient) (show 0≤(q:ℤ)-1 by omega)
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
        ⟨QJ b (Zq q hk.le),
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
  rw [(hc.pow_right a).sum_divisors_mul, hs, Qu hq] at he
  have h := congrArg (λ v : ℕ ↦ (v : ℤ)) he
  push_cast at h
  have hg := geom_sum_mul (q : ℤ) (a + 1)
  rw [pow_succ] at hg
  linear_combination (q - 1 : ℤ) * h - (s : ℤ) * hg

/-- Above the first exponent and below the base divisor sum in excess,
the completing prime lies in a strict interval of length one. -/
theorem primePowerCompletionWindow {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s) (ha : 2 ≤ a) (ke : e < s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (s : ℤ) < (2 * m - s : ℤ) * q ∧ (2 * m - s : ℤ) * q < 2 * m := by
  have hi := primePowerCompletionIdentity hq hc hs he
  let Q : ℤ := q
  let S : ℤ := s
  let D : ℤ := 2 * m - S
  let H : ℤ := 2 * m - D * Q
  change H * Q ^ a = S + e * (Q - 1) at hi
  have hQ : 1 < Q := by dsimp [Q]; exact_mod_cast hq.one_lt
  have hE : (e : ℤ) < S := by dsimp [S]; exact_mod_cast ke
  have hS : 0 < S := by have := Int.natCast_nonneg e; omega
  have hH : 0 < H := by
    by_contra! h
    have ht := mul_nonpos_of_nonpos_of_nonneg h (Z6 (by omega : 0 ≤ Q) a)
    have hh := Qx (Int.natCast_nonneg e) (by omega : 0 ≤ Q-1)
    omega
  have f1 : Q ^ 2 ≤ Q ^ a := pow_le_pow_right₀ (by omega) ha
  have m5 := Qi f1 hH.le
  have b2 := Z9 hE (by omega : 0 < Q-1)
  have hl : H * Q * Q < S * Q := by nlinarith [hi, m5, b2]
  have jm : H * Q < S := lt_of_mul_lt_mul_right hl (by omega : 0 ≤ Q)
  change S < D * Q ∧ D * Q < 2 * m
  refine ⟨?_, by dsimp [H] at hH; omega⟩
  by_contra! h
  have e6 := Qx (ZL.mpr h) (by omega : 0 ≤ Q-1)
  dsimp [H, D] at jm e6
  nlinarith

/-- A deficiency smaller than the fresh odd prime gives the same strict
window, including the lower bound on the completing prime. -/
theorem primePowerDeficiencyWindow {m q a j s : ℕ} (hq : q.Prime) (ho : Odd q)
    (hc : m.Coprime q) (hs : (∑ d ∈ m.divisors, d) = s) (ha : 2 ≤ a)
    (hj : j < q)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) + j = 2 * (m * q ^ a)) :
    (s : ℤ) < (2 * m - s : ℤ) * q ∧ (2 * m - s : ℤ) * q < 2 * m := by
  rw [(hc.pow_right a).sum_divisors_mul, hs, Qu hq] at he
  have h := congrArg (λ v : ℕ ↦ (v : ℤ)) he
  push_cast at h
  have hg := geom_sum_mul (q : ℤ) (a + 1)
  rw [pow_succ] at hg
  let H : ℤ := 2 * m - (2 * m - s) * q
  have hi : H * (q : ℤ) ^ a = s - j * (q - 1 : ℤ) := by
    dsimp [H]
    linear_combination (q - 1 : ℤ) * h - (s : ℤ) * hg
  have bn : 1 < (q : ℤ) := by exact_mod_cast hq.one_lt
  have ng : (j : ℤ) < q := by exact_mod_cast hj
  have f1 : (q : ℤ) ^ 2 ≤ (q : ℤ) ^ a := pow_le_pow_right₀ (by omega) ha
  have hH : 0 < H := by
    have hn : H ≠ 0 := by
      intro b2
      have hd : (q : ℤ) ∣ 2 * m := ⟨2*m-s, by dsimp [H] at b2; linarith⟩
      have n5 : q ∣ 2 * m := by exact_mod_cast hd
      rcases hq.dvd_mul.mp n5 with nu | ns
      · have := Qk (by decide : 0 < 2) nu
        obtain ⟨k,hk⟩ := ho
        omega
      · exact (Nat.Prime.not_dvd_one hq) (hc ▸ Nat.dvd_gcd ns (dvd_refl q))
    by_contra! hh
    have ez : H ≤ -1 := by omega
    have c2 := Qy ez (Z6 (by omega : 0 ≤ (q : ℤ)) a)
    have ko := Qy ng.le (by omega : 0 ≤ (q : ℤ)-1)
    nlinarith
  have m5 := Qi f1 hH.le
  have ov := Qx (Int.natCast_nonneg j) (by omega : 0 ≤ (q : ℤ)-1)
  have c9 : H * (q : ℤ) < s := by
    have kn := mul_pos hH (mul_pos (by omega : 0 < (q : ℤ)) (by omega : 0 < (q : ℤ)-1))
    nlinarith
  constructor
  · by_contra! hh
    have e6 := Qx (ZL.mpr hh) (by omega : 0 ≤ (q : ℤ)-1)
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
    have pj : k = 0 := by simpa using hk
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
    by_cases kr : k < d
    · exact ⟨ds.sum, by omega, by omega, ds.toFinset, old_subset,
        sum_toFinset_of_nodup b6.1⟩
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp b6.1 (k - d) (by omega)
      have e5 : d ∉ t := by
        intro h
        exact b6.2.2 d (List.mem_toFinset.mp (ht h)) d (by simp) rfl
      refine ⟨d + i, by omega, by omega, insert d t, ?_, ?_⟩
      · exact Zm (by simp) (ht.trans old_subset)
      · rw [QE e5, hs]

/-- The sort-based gap certificate supplies a subset sum at most (G-1)
below each target. This is the directed bound used by Fang's last-prime reduction. -/
theorem attained_below_of_gapUpTo {n G k : ℕ}
    (d8 : GapUpTo n G) (hG : 0 < G) (hk : k ≤ ∑ d ∈ n.properDivisors, d) :
    ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum n.properDivisors i := by
  let ds := n.properDivisors.sort
  have b6 : ds.Nodup := QG _ _
  have dz : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  have a5 := sum_toFinset_of_nodup b6
  rw [dz] at a5
  have h : ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i :=
    attained_below_of_prefixGap d8.prefixGapBound_sort hG b6 k (a5 ▸ hk)
  rwa [dz] at h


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
    simpa [QO, QA] using
      (Qu (k := 1) (f := id) hp)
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
  have bk : s < 2 * u := by
    change (∑ d ∈ u.divisors, d) < 2 * u
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at c0
    omega
  have hd : (D : ℤ) = 2 * (u : ℤ) - s := by
    dsimp [D]
    push_cast [QW bk.le]
    rfl
  obtain ⟨hl, hh⟩ := OddWeird.primePowerCompletionWindow hp hc (s := s) rfl ha hE he
  rw [← hd] at hl hh
  have jm : s < D * p := by exact_mod_cast hl
  have ez : D * p < 2 * u := by exact_mod_cast hh
  have n5 : D + s = 2 * u := Qd bk.le
  constructor
  · symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p D]
      omega
  have iden := OddWeird.primePowerCompletionIdentity hp hc (s := s) rfl he
  rw [← hd] at iden
  have e6 : D * p ≤ 2 * u := ez.le
  have k5 : 1 ≤ p := hp.one_lt.le
  exact_mod_cast (show ((2 * u - D * p : ℕ) : ℤ) * (p : ℤ)^a =
      (s : ℤ) + (E : ℤ) * ((p - 1 : ℕ) : ℤ) by
    push_cast [QW e6, QW k5]
    exact iden)


end OddWeirdSubproblems

/-! Use the merged final-prime gap theorem with a finite low-excess check. -/

namespace OddWeirdSubproblems

open Finset
open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

/-- A fixed cofactor with a central interval reduces the last prime to a
finite list of low excesses. The cutoff is a hypothesis on the completion. -/
theorem lastPrime_not_weird_of_small_excess_check {B u p a C G : ℕ}
    (hu : 1 < u) (hp : p.Prime) (s8 : 3 ≤ p) (hc : u.Coprime p) (ha : 0 < a)
    (c2 : u * p ^ a < B)
    (b0 : ∀ d ∈ (u * p ^ a).properDivisors, d.Deficient)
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
    have h := (Qr (2 * C + 8 * G + 8) (by omega : 0 < 2 * G + 1)).trans g9
    omega
  have ox : 2 ≤ u - T := c0
  have mg : C ≤ s := by omega
  have nl : 0 < E := Q5 hw.1
  have he : (∑ d ∈ n.divisors, d) = 2 * n + E := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have o0 : n < ∑ d ∈ n.properDivisors, d := hw.1
    dsimp [E]
    omega
  have ak : ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) - 2 * (n : ℤ) = E := by
    rw [Qs, he]
    push_cast
    ring
  by_cases d5 : E < C
  · rcases c9 E nl d5 with ⟨t, ht, a5⟩ | ⟨n0, k6⟩
    · have b4 := properDivisors_subset_of_dvd hw.1.pos (Qg u (p ^ a))
      have iu : (∑ d ∈ t, (d : ℤ)) = (E : ℤ) := by rw [← Nat.cast_sum, a5]
      exact hw.2 (pseudoperfect_of_excess hw.1.pos (ht.trans b4) (iu.trans ak.symm))
    by_cases i5 : a = 1
    · have da : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E := by
        simpa [n, i5] using he
      have e6 : D * p = s - E := lastPrime_dvd_of_excess hp hc da
      exact n0 (Zk ⟨p, e6.symm⟩)
    · have jr : 2 ≤ a := by omega
      have iq : u.Deficient := by change T < u; omega
      obtain ⟨s0, ni⟩ :=
        lastPrime_forced_of_small_excess hp hc jr iq (d5.trans_le mg) he
      have f1 : p ^ 2 ≤ p ^ a := Ql hp.pos jr
      rcases k6 with h | h | h
      · exact h s0
      · rw [← s0] at h
        exact c2.not_ge (h.trans (Qb u f1))
      · rw [← s0] at h
        exact (h.not_ge ((Qb (2 * u - D * p) f1).trans_eq ni))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have high : (C : ℤ) ≤ (ArithmeticFunction.sigma 1 (u * p ^ (j + 1)) : ℤ) -
        2 * ((u * p ^ (j + 1) : ℕ) : ℤ) := by
      change (C : ℤ) ≤ _ - 2 * (n : ℤ)
      rw [ak]
      exact_mod_cast Nat.le_of_not_lt d5
    have cg : (∑ d ∈ u.properDivisors, (d : ℤ)) = (T : ℤ) := by simp [T]
    have kh : (2 * (G : ℤ) + 1) * (2 * (C : ℤ) + 8 * (G : ℤ) + 8) ≤
        ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [cg]
      exact_mod_cast g9
    have ir : (2 : ℤ) ≤ (u : ℤ) - ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [cg]
      omega
    refine certified_prime_power hu hp hc s8 b0 (C : ℤ) (G : ℤ)
      (by omega) (by omega) high kh (λ _ ↦ ir) ?_ ?_ hw
    · intro y hy s4
      rw [cg] at s4
      have dj : y = (y.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      obtain ⟨t, ht, s7⟩ := a4 y.toNat (by omega) (by omega)
      refine ⟨t, ht, ?_⟩
      rw [dj, ← Nat.cast_sum, s7]
    · intro k hk nf
      rw [cg] at nf
      have ph : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      obtain ⟨i, hi, pm, t, ht, s7⟩ := attained_below_of_gapUpTo
        (gapUpTo_of_central_and_low hG hT a4 g5) hG (k := k.toNat) (by omega)
      refine ⟨(i : ℤ), ⟨t, ht, ?_⟩, by omega, by omega⟩
      rw [← Nat.cast_sum, s7]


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
    have n3 : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, n3, ih (λ t ht ↦ hf t (Qh _ ht))]

theorem lastPrimeBoxOk_closes {B G k : ℕ} {b : Box}
    (a6 : lastPrimeBoxOk B b G k = true) : b.ClosedBelow B := by
  dsimp only [lastPrimeBoxOk] at a6
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at a6
  obtain ⟨⟨⟨⟨⟨⟨hu, hG, hC, hD, hr, g9, k5⟩, e7⟩, c6⟩, s1⟩, a3⟩, d5⟩ := a6
  intro xs ys ⟨a8, htailFit, c1⟩ hv hB hw b0
  have h9 : xs = b.minimum := coordinates_eq_of_fixed a8 e7
  subst xs
  have o1 : ys.length = 1 := c1.trans hr
  obtain ⟨⟨p, a⟩, rfl⟩ : ∃ y : ℕ × ℕ, ys = [y] := by
    cases ys with
    | nil => simp at o1
    | cons y rest =>
      have he : rest = [] := Q6.mp (by simpa using o1)
      exact ⟨y, by rw [he]⟩
  obtain ⟨ei, s8, hp, a0, ha, _⟩ := htailFit
  have g7 : number (b.minimum ++ [(p, a)]) = number b.minimum * p ^ a := by
    rw [number_append, number_cons]
    simp only [show number [] = 1 from rfl, mul_one]
  rw [g7] at hB hw b0
  have s5 := primeCoordinates_left hv
  have a5 := divisorSum_eq s5
  have x9 := properSum_of_validCoordinates s5
  have b4 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number b.minimum)
  have hc : (number b.minimum).Coprime p := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hp s5.1 λ x hx ↦
      ((Qv.mp hv.2).2.2 x hx (p, a) (by simp)).ne.symm
  obtain ⟨a4, b6, g6⟩ :=
    prefixCoverFromData s5 c6 k5 hC hG s1 a3
  rw [← x9] at a4 g9
  have c0 : 2 ≤ number b.minimum - ∑ d ∈ (number b.minimum).properDivisors, d := by
    rw [a5, b4] at hD
    omega
  refine lastPrime_not_weird_of_small_excess_check hu hp s8 hc ha hB b0 hC hG
    g9 c0 a4 ((lowDensityOk_sound b6 s1).mono g6) ?_ hw
  dsimp only
  intro E po r5
  obtain h0 | m4 | ⟨n0, a9⟩ :=
    (by
      have h := d5 E (Za.mpr r5)
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h :
        E = 0 ∨ (subsetBits (buildCentralCover (b.minimum.take k)).seed).testBit E = true ∨
          ((divisorSum b.minimum - E) % (2 * number b.minimum - divisorSum b.minimum) ≠ 0 ∧ _))
  · omega
  · obtain ⟨t, ht, a5⟩ := testBit_subsetBits b6 m4
    exact Or.inl ⟨t, ht.trans g6, a5⟩
  · rw [← a5]
    refine Or.inr ⟨n0, ?_⟩
    rcases a9 with h | h | h | h
    · exact Or.inl (λ he ↦ (h.not_ge (he ▸ ei)).elim)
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
  | @cons a b as bs o0 kk ih =>
    cases i with
    | zero =>
      simp only [splitPivot, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, [], b, bs, rfl, .nil, o0, kk⟩
    | succ i =>
      cases hp : splitPivot as i with
      | none => simp [splitPivot, hp] at hs
      | some triple =>
        obtain ⟨ls, p, rs⟩ := triple
        simp only [splitPivot, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        obtain ⟨oc, ys, x, zs, ny, hy, hx, hz⟩ := ih i hp
        exact ⟨congrArg (List.cons a) oc, b :: ys, x, zs,
          congrArg (List.cons b) ny, .cons o0 hy, hx, hz⟩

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
    refine ⟨Qm (Qz hp _) hm, Qm (Qz hp _) hc, ?_⟩
    calc
      s.prime ^ s.exponent * number (ss.map Slot.minimum) *
          (s.prime ^ (x.2 - s.exponent) * exponentCost ss xs) =
        (s.prime ^ s.exponent * s.prime ^ (x.2 - s.exponent)) *
          (number (ss.map Slot.minimum) * exponentCost ss xs) := by ac_rfl
      _ = s.prime ^ x.2 * (number (ss.map Slot.minimum) * exponentCost ss xs) := by
        rw [← ZM, QM he]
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
    have hd : 0 < s.prime ^ (x.2 - s.exponent) := Qz hp _
    change s.prime ^ (x.2 - s.exponent) * exponentCost ss xs ≤ room at hc
    have g8 := (Qn _ ht).trans hc
    have a3 := (Qr _ hd).trans hc
    have he : x.2 ≤ (exponentCapSlot room s).2 := by
      cases hs : s.fixed
      · have hl := QS hx.1 g8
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
    obtain ⟨e3, before, actual, after, x3, hb, hx, ha⟩ := splitPivot_rel hf i hp
    let room := exponentBudget B b
    have z0 : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ room := by
      obtain ⟨j9, _, c2⟩ := cost_pos_and_bound hf
      apply (QF (exponentCapSlots_minimum_eq b ▸ j9)).2
      rw [← exponentCapSlots_minimum_eq, Nat.mul_comm]
      exact c2.trans (by omega)
    let w := pivot.prime ^ (actual.2 - pivot.exponent)
    let l := exponentCost left before
    let r := exponentCost right after
    have q9 : l * w * r ≤ room := by
      simpa only [e3, x3, cost_append hb, exponentCost, Nat.mul_assoc, w, l, r] using z0
    have y4 : 0 < l := (cost_pos_and_bound hb).2.1
    have x8 : 0 < r := (cost_pos_and_bound ha).2.1
    have s9 : 0 < pivot.prime := Q7.trans hx.1
    have bi : 0 < w := Qz s9 _
    have cx : l ≤ room := (Qn _ bi).trans
      ((Qn _ x8).trans q9)
    have cq : r ≤ room := (Qr _ (Qm y4 bi)).trans q9
    have dn : w ≤ room := (Qr _ y4).trans
      ((Qn _ x8).trans q9)
    have v8 (R e : ℕ) (hl : l ≤ R) (hr : r ≤ R)
        (he : actual.2 ≤ pivot.exponent + e) :
        indexProduct (xs ++ ys) ≤ indexProduct (capCoordinates R left pivot right e) := by
      have y5 := indexProduct_cap hb hl
      have u6 := indexProduct_cap ha hr
      have eg := index_le_of_numericalFit hx he
      rw [x3]
      simp only [capCoordinates, indexProduct, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons] at y5 u6 ⊢
      exact QY y5
        (QY eg u6 (coordinate_prod_nonneg after) (index_nonneg _ _))
        (Qx (index_nonneg _ _) (coordinate_prod_nonneg after))
        (coordinate_prod_nonneg (left.map (exponentCapSlot R)))
    by_cases nz : actual.2 < pivot.exponent + threshold
    · exact ⟨_, v8 room (threshold - 1) cx cq (by omega), a2⟩
    · have k6     : pivot.prime ^ threshold ≤ w := Ql s9  (by omega)
      have s2      : pivot.prime ^ threshold * (l * r) ≤ room := by
        calc
          pivot.prime ^ threshold * (l * r) ≤ w * (l * r) :=
            Qc _ k6
          _ = l * w * r := by ac_rfl
          _ ≤ room := q9
      have q4 : l * r ≤ room / pivot.prime ^ threshold :=
        (QF (Qz s9 _)).2 (by rw [Nat.mul_comm]; exact s2)
      have et : actual.2 - pivot.exponent ≤ Nat.log pivot.prime room :=
        QS hx.1 dn
      have b7 := hx.2.2.1
      exact ⟨_, v8 _ (Nat.log pivot.prime room)
        ((Qn _ x8).trans q4)
        ((Qr _ y4).trans q4) (by omega), f7⟩

/-- A successful shared exponent cap excludes every abundant member of the box
below the supplied cutoff. -/
theorem jointExponentCapOk_closes {b : Box} {B i threshold : ℕ}
    (b9 : 1 < b.next) (a0 : Odd b.next)
    (c7 : jointExponentCapOk B b i threshold = true) : b.ClosedBelow B := by
  intro xs ys a1 d2 a7 hw _
  obtain ⟨cs, d7, n2⟩ := jointCaps_sound b9 a0 a1 a7 c7
  unfold indexProduct at d7
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq d2, ← Nat.abundancyIndex] at d7
  have hc : (divisorSum cs : ℚ) ≤ 2 * number cs := by
    exact_mod_cast (Q4 n2 : divisorSum cs ≤ 2 * number cs)
  have hz : (0 : ℚ) ≤ number cs := by positivity
  have m5 : (divisorSum cs : ℚ) / number cs ≤ 2 := by
    refine (QZ hc hz).trans ?_
    by_cases h0 : (number cs : ℚ) = 0 <;> simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (d7.trans m5)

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
  have k2 {r : ℕ} (hr : s * (r + 1) < 2 * (u * r)) : s < δ * r := by
    have e6 := congrArg (· * r) hδ
    rw [Nat.add_mul] at e6
    rw [Nat.mul_add, Nat.mul_one] at hr
    nlinarith
  have jd := k2 hp
  have bg := k2 hq
  have hx : x + s = δ * p := Qd jd.le
  have hy : y + s = δ * q := Qd bg.le
  have ot : x * y + δ * E = 2 * u * s := by
    zify at hδ hx hy he ⊢
    linear_combination
      - (δ : ℤ) * he + ((δ : ℤ) * p * q + s) * hδ +
      (y : ℤ) * hx + ((δ : ℤ) * p - s) * hy
  exact ⟨Q5 hs, Q5 jd, Q5 bg, by omega⟩

/-- For a primitive abundant completion by two new primes of exponent one,
each specified excess restricts the smaller prime to the divisors of one integer. -/
theorem twoTail_dvd_of_excess {u p q E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (c4 : p < q)
    (j5 : u.Coprime p) (j2 : u.Coprime q)
    (j3 : (u * p).Deficient) (r1 : (u * q).Deficient)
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
    simpa [QO, QA] using
      (Qu (k := 1) (f := id) hr)
  have factor {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) :
      (∑ d ∈ (u * r).divisors, d) = s * (r + 1) := by
    rw [hc.sum_divisors_mul, primeSum hr]
  have reduced {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) (hd : (u * r).Deficient) :
      s * (r + 1) < 2 * (u * r) := by
    rw [← factor hr hc, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hd
    omega
  have e6 : (u * p).Coprime q := j2.mul_left (hp.coprime_iff_not_dvd.mpr
    λ hd ↦ hp.ne_one (((QR hq).mp hd).resolve_right c4.ne))
  rw [e6.sum_divisors_mul, factor hp j5, primeSum hq] at he
  obtain ⟨hδ, hx, hy, z2⟩ :=
    twoTail_factorization (reduced hp j5 j3) (reduced hq j2 r1) he
  change 0 < x at hx
  change 0 < y at hy
  change x * y = K at z2
  have h9 : x + s = δ * p := Qd (ZO hx).le
  have p6 : y + s = δ * q := Qd (ZO hy).le
  refine ⟨hδ, hx, z2 ▸ Qm hx hy, ⟨y, z2.symm⟩, ?_, ?_, ?_⟩
  · rw [← z2]
    exact Qb x (Zr (Qb δ c4.le) s)
  · rw [h9, Nat.mul_comm δ p, Zu _ hδ]
  · rw [← z2, Nat.mul_comm x y, Zu _ hx, p6, Nat.mul_comm δ q,
      Zu _ hδ]


/-- Cover the central excesses by divisors and test only the missing low excesses
using the two-prime factorization. -/
theorem twoTail_not_weird_of_cover_and_remainders {u p q C : ℕ}
    (hp : p.Prime) (hq : q.Prime) (c4 : p < q)
    (j5 : u.Coprime p) (j2 : u.Coprime q)
    (j3 : (u * p).Deficient) (r1 : (u * q).Deficient)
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
  have r6      : HasSubsetSum n.properDivisors e := by
    by_cases c9 : e < C
    · rcases d5 e (Q5 ha) c9 with h | h
      · exact h
      · exact (h (Zk
          (twoTail_dvd_of_excess hp hq c4 j5 j2 j3 r1 he).2.2.2.1)).elim
    · exact a4 e (by omega) (by dsimp [e]; omega)
  obtain ⟨t, ht, me⟩ := r6
  refine ⟨hw.1.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have k2 := QL (f := λ v : ℕ ↦ v) ht
  change (∑ d ∈ n.properDivisors \ t, d) + (∑ d ∈ t, d) = T at k2
  dsimp [e] at me
  omega


end OddWeirdSubproblems

/-! Bounds and congruences for a primitive abundant completion by two new primes. -/

namespace OddWeirdSubproblems

open Finset

theorem twoTail_sigma {u p q : ℕ} (hp : p.Prime) (hq : q.Prime) (c4 : p < q)
    (j5 : u.Coprime p) (j2 : u.Coprime q) :
    ∑ d ∈ (u * p * q).divisors, d = (∑ d ∈ u.divisors, d) * (p + 1) * (q + 1) := by
  have primeSum {r : ℕ} (hr : r.Prime) : ∑ d ∈ r.divisors, d = r + 1 := by
    simpa [QO, QA] using
      (Qu (k := 1) (f := id) hr)
  have e6 : (u * p).Coprime q := j2.mul_left (hp.coprime_iff_not_dvd.mpr
    λ hd ↦ hp.ne_one (((QR hq).mp hd).resolve_right c4.ne))
  rw [e6.sum_divisors_mul, j5.sum_divisors_mul, primeSum hp, primeSum hq]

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
  have hd : M ∣ 2 * u - s := QQ _ _
  have hσ : M ∣ s := Zd _ _
  have t1 : M ∣ 2 * u := Qd hs ▸ Nat.dvd_add hd hσ
  have op : M ∣ 2 * (u * p * q) := by
    simpa only [Nat.mul_assoc] using
      (t1.trans (Qg _ p)).trans (Qg _ q)
  have ks : M ∣ s * (p + 1) * (q + 1) :=
    (hσ.trans (Qg _ (p + 1))).trans (Qg _ (q + 1))
  have hE : M ∣ E := by
    have b4 := Z1 ks op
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
    (j5 : u.Coprime p) (j2 : u.Coprime q)
    (fd : (u * p).Deficient) (nr : (u * q).Deficient)
    (he : ∑ d ∈ (u * p * q).divisors, d = 2 * (u * p * q) + E)
    (il : 0 < E) (a7 : u * p * q < B)
    (r2    : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let x := D * (H + 1) - s
      B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x) :
    p ≤ H := by
  by_contra! h
  have f0 : H + 1 ≤ p := h
  rcases r2 with hs | hf
  · exact a7.not_ge (hs.trans (Qj (Qb _ f0)
      ((Qe f0 2).trans d8)))
  · let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    obtain ⟨hD, _, hK, _, mf, _, _⟩ := twoTail_dvd_of_excess hp hq c4 j5 j2 fd nr he
    have hx : D * (H + 1) - s ≤ D * p - s :=
      Zr (Qb D f0) s
    have d7 := hf.trans ((Qj hx hx).trans mf)
    have jv : 0 < D * E := Qm hD il
    change 0 < 2 * u * s - D * E at hK
    change 2 * u * s ≤ 2 * u * s - D * E at d7
    omega

theorem twoTail_larger_le_of_certificate {B u s p q E L Q : ℕ}
    (a2 : L ≤ p) (c4 : p < q) (hs : s ≤ 2 * u)
    (hL : s < (2 * u - s) * L) (hE : 0 < E) (a7 : u * p * q < B)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E)
    (r2    : B ≤ u * L * (Q + 1) ∨
      s * (L + 1) ≤ ((2 * u - s) * L - s) * (Q + 1)) :
    q ≤ Q := by
  by_contra! h
  have hq : Q + 1 ≤ q := h
  rcases r2 with jy | hr
  · exact a7.not_ge (jy.trans (Qj (Qb _ a2) hq))
  · let D := 2 * u - s
    let x := D * L - s
    let y := D * q - s
    have kx : s ≤ D * q :=
      (Nat.le_of_lt hL).trans (Qb D (a2.trans c4.le))
    have hD : D + s = 2 * u := Qd hs
    have hx : x + s = D * L := Qd hL.le
    have hy : y + s = D * q := Qd kx
    have v7 := hr.trans (Qb x hq)
    change s * (L + 1) ≤ x * q at v7
    have y5 : s * (q + 1) ≤ y * L := by
      zify at v7 hx hy ⊢
      linear_combination v7 + (q : ℤ) * hx - (L : ℤ) * hy
    have u6 : y * p + E = s * (q + 1) := by
      zify at he hD hy ⊢
      linear_combination -he + (p * q : ℤ) * hD + (p : ℤ) * hy
    have t2 := Qb y a2
    omega

/-- The small-excess test needs to cover only the attainable congruence classes.
The final-prime equation forces divisibility at the actual head prime. -/
theorem twoTail_not_weird_of_filtered_band {u p q C : ℕ}
    (hp : p.Prime) (hq : q.Prime) (c4 : p < q)
    (j5 : u.Coprime p) (j2 : u.Coprime q)
    (z4 : Odd u) (n4 : Odd p) (w5 : Odd q)
    (j3 : (u * p).Deficient) (hC : C ≤ u * p * q)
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
    rw [← twoTail_sigma hp hq c4 j5 j2, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have c0   : s * (p + 1) < 2 * (u * p) := by
    have a5 := j5.sum_divisors_mul
    have z8 : ∑ d ∈ p.divisors, d = p + 1 := by
      simpa [QO, QA] using
        (Qu (k := 1) (f := id) hp)
    change (∑ d ∈ (u * p).divisors, d) = s * (∑ d ∈ p.divisors, d) at a5
    rw [z8, Nat.sum_divisors_eq_sum_properDivisors_add_self] at a5
    change (∑ d ∈ (u * p).properDivisors, d) < u * p at j3
    omega
  have hs : s ≤ 2 * u := by
    by_contra! h
    have hh := Qc p h.le
    rw [Nat.mul_add] at c0
    nlinarith
  have mu : s ≤ D * p := by
    have hh := congrArg (· * p) (Qd hs)
    change (D + s) * p = (2 * u) * p at hh
    rw [Nat.add_mul] at hh
    rw [Nat.mul_add, Nat.mul_one] at c0
    nlinarith
  have r6      : HasSubsetSum n.properDivisors E := by
    by_cases r5 : E < C
    · obtain ⟨i7, h4⟩ := twoTail_excess_congruences hs z4 n4 w5 he
      rcases d5 E hE r5 i7 h4 with ⟨t, ht, a5⟩ | n0
      · exact ⟨t, ht.trans (properDivisors_subset_of_dvd hw.1.pos
          ⟨p * q, by simp [n, Nat.mul_assoc]⟩), a5⟩
      · exact (n0 (Zk (twoTail_excess_affine hs mu he))).elim
    · exact a4 E (by omega) (by dsimp [E]; omega)
  obtain ⟨t, ht, a5⟩ := r6
  refine ⟨hw.1.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have k2 := QL (f := λ v : ℕ ↦ v) ht
  change (∑ d ∈ n.properDivisors \ t, d) + (∑ d ∈ t, d) = T at k2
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
    (k7 : L ≤ p) (p4 : p ≤ H) (u8 : q ≤ Q) (c4 : p < q) (hp : 0 < p)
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
  have ey : p * G + 2 * C ≤ T + 1 :=
    (Qe (Qc G p4) _).trans g8
  have u3 : u + 2 * C ≤ (p + 1) * T + 1 :=
    a7.trans (Qe (Qc T (Zf k7)) 1)
  change Q * G + 2 * C ≤ L * T + s + 1 at a3
  have t9     : q * G + 2 * C ≤ p * T + s + 1 :=
    (Qe                   (Qc                   G u8) _).trans
      (a3.trans    (by
        have hm := Qc T k7
        omega))
  let loss := 2 * C - 1
  have oy : loss + 1 = 2 * C := by dsimp [loss]; omega
  have z6 : u + loss ≤ (p + 1) * T := by omega
  have h7 := Qb p z6
  rw [Nat.mul_add, Nat.mul_comm p u] at h7
  have fq := Qr loss hp
  have ee     : u * p + 2 * C ≤ (q + 1) * (p * T + s) + 1 := by
    have g2    : p * ((p + 1) * T) ≤ (q + 1) * (p * T + s) := by
      calc
        p * ((p + 1) * T) = (p + 1) * (p * T) := by ac_rfl
        _ ≤ (q + 1) * (p * T + s) :=
          Qj (Zf c4.le) (QP _ _)
    omega
  simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
  refine ⟨⟨ey, u3⟩, ?_⟩
  rw [number_append, divisorSum_append]
  rw [show number [(p, 1)] = p by simp [number],
    show divisorSum [(p, 1)] = 1 + p by simp [divisorSum, powerSum]]
  change (q * G + 2 * C ≤ s * (1 + p) - u * p + 1 ∧
    u * p + 2 * C ≤ (q + 1) * (s * (1 + p) - u * p) + 1)
  rw [hT]
  exact ⟨t9, ee⟩

/-- The exact head belongs to the checked odd progression. Either its excess
was in the seed, or the corresponding matrix entry rejects it. -/
theorem twoTailRemaindersOk_sound {s D L H C p : ℕ} {seed : List ℕ}
    (hL : Odd L) (hp : Odd p) (k7 : L ≤ p) (p4 : p ≤ H)
    (a6 : twoTailRemaindersOk s D L H C (subsetBits seed) = true) :
    ∀ E < C, E % Nat.gcd D s = 0 → E % 4 = 2 →
      (subsetBits seed).testBit E = true ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0 := by
  intro E r5 i7 h4
  by_cases m4 : (subsetBits seed).testBit E = true
  · exact Or.inl m4
  right
  have hE : E ∈ twoTailHoles C (Nat.gcd D s) (subsetBits seed) := by
    simp [twoTailHoles, List.mem_filter, r5, i7, h4, m4]
  let i := (p - L) / 2
  have hi : L + 2 * i = p := by
    obtain ⟨a, ha⟩ := hL
    obtain ⟨b, hb⟩ := hp
    dsimp [i]
    omega
  have ic : i ∈ List.range ((H - L) / 2 + 1) := by
    apply Za.mpr
    dsimp [i]
    omega
  unfold twoTailRemaindersOk at a6
  have check := Zz.mp (Zz.mp a6 E hE) i ic
  exact Q4 (by simpa only [hi] using check)

/-- Once the two exponents are known to be one, lift from the core and
discharge the small excesses by the same seed and affine remainders. -/
theorem twoTail_no_weird_of_prefix_band {b : Box} {L H Q G k p q : ℕ}
    (o6 : PrimeCoordinates b.minimum)
    (f8 : PrimeCoordinates (b.minimum ++ [(p, 1), (q, 1)]))
    (j5 : (number b.minimum).Coprime p) (j2 : (number b.minimum).Coprime q)
    (z4 : Odd (number b.minimum)) (hL : Odd L)
    (hp : p.Prime) (hq : q.Prime) (n4 : Odd p) (w5 : Odd q)
    (k7 : L ≤ p) (p4 : p ≤ H) (u8 : q ≤ Q) (c4 : p < q)
    (j3 : (number b.minimum * p).Deficient) :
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
  intro pre data C u s T hC hG fo f5 g8 a7 a3 c6 g5 k9 n0
  have a5 := properSum_of_validCoordinates o6
  have hs : u ≤ s := by
    have s7 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    rw [← divisorSum_eq o6] at s7
    change s = _ at s7
    omega
  obtain ⟨a4, b6, g6⟩ :=
    prefixCoverFromData o6 c6 f5 hC hG g5 k9
  have kl : 2 * C ≤ ∑ d ∈ u.properDivisors, d := by
    have hp := primeCoordinates_left ((Zp k b.minimum).symm ▸ o6 :
      PrimeCoordinates (b.minimum.take k ++ b.minimum.drop k))
    have c8 : number pre ∣ u := by
      dsimp only [u, pre]
      conv_rhs => rw [← Zp k b.minimum, number_append]
      exact Qg _ _
    have b4 := properDivisors_subset_of_dvd (number_pos o6.1) c8
    have c9 := properSum_of_validCoordinates hp
    exact (c9.symm ▸ f5).trans (Qq b4)
  have hd := (lowDensityOk_sound b6 g5).mono g6
  have cu := liftPairOk_of_endpoints hC hs k7 p4 u8 c4 hp.pos g8 a7 a3
  have r0 := knownTailLiftOk_sound f8 hC hG kl hd
    (a5.symm ▸ a4) cu
  have g7 : number (b.minimum ++ [(p, 1), (q, 1)]) = u * p * q := by
    rw [number_append]
    simp only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one,
      Nat.mul_assoc, u]
  rw [g7] at r0
  apply twoTail_not_weird_of_filtered_band hp hq c4 j5 j2 z4 n4 w5 j3
    (fo.trans ((Qn _ hp.pos).trans (Qn _ hq.pos)))
    r0
  dsimp only
  rw [← divisorSum_eq o6]
  intro E hE r5 hM h4
  rcases twoTailRemaindersOk_sound hL n4 k7 p4 n0 E r5 hM h4 with m4 | hn
  · obtain ⟨t, ht, a5⟩ := testBit_subsetBits b6 m4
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
  · simpa only [ZB h] using nextThreshold_odd b
  · simpa only [ZH h] using a0

private theorem closeBelow_twoTailStart {B : ℕ} {b : Box}
    (hr : b.remaining = 2) (a0 : Odd b.next) (c0 : divisorSum b.minimum < 2 * number b.minimum)
    (h : ({b with next := twoTailStart b} : Box).ClosedBelow B) : b.ClosedBelow B := by
  rcases b with ⟨ss, start, r⟩
  change r = 2 at hr
  subst r
  apply closeBelow_jump_next h
  intro p u2 b1 hp n4
  let b : Box := ⟨ss, start, 2⟩
  have x5 : p < nextThreshold b := by
    by_contra! hn
    have b7 : Odd (max b.next (nextThreshold b)) := by
      rcases le_total b.next (nextThreshold b) with hh | hh
      · simpa only [ZB hh] using nextThreshold_odd b
      · simpa only [ZH hh] using a0
    exact b1.not_ge (firstAllowedOdd_le_prime b7 n4 hp (max_le u2 hn) 32)
  apply closedBelow_of_closed
  apply close_nondeficient_squarefree_prefix (by decide)
  have c2 := threshold_odd_product_le n4 x5 c0
  have b2 := congrArg (· * p) (Qd c0.le)
  let m := number (ss.map Slot.minimum)
  let s := divisorSum (ss.map Slot.minimum)
  change (2 * m - s) * p ≤ s at c2
  change ((2 * m - s) + s) * p = (2 * m) * p at b2
  change 2 * m * p ≤ s * (1 + p)
  rw [Nat.add_mul] at b2
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem bandCoordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have n3 : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, n3, ih (λ t ht ↦ hf t (Qh _ ht))]

private theorem twoTail_exponents_eq_one {B u L p q a e low : ℕ}
    (hL : L ≤ p) (c4 : p + 2 ≤ q) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (he : 0 < e) (g0 : low ≤ p * q)
    (c2 : B ≤ u * low * L) (a7 : u * p ^ a * q ^ e < B) :
    a = 1 ∧ e = 1 := by
  have a2 : B ≤ u * p * q * L := by
    simpa only [Nat.mul_assoc] using
      c2.trans (Qc L (Qb u g0))
  have z8 : p ≤ p ^ a := by simpa using Ql hp ha
  have mj : q ≤ q ^ e := by simpa using Ql hq he
  constructor
  · by_contra! h
    have br : p * p ≤ p ^ a := by
      simpa only [pow_two] using Ql hp (show 2 ≤ a by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      calc
        u * p * q * L = u * (p * L) * q := by ac_rfl
        _ ≤ _ := Qj (Qb _
          ((Qb _ hL).trans br)) mj
    exact a7.not_ge (a2.trans hh)
  · by_contra! h
    have mn : q * q ≤ q ^ e := by
      simpa only [pow_two] using Ql hq (show 2 ≤ e by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      rw [Nat.mul_assoc (u * p) q L]
      exact Qj (Qb _ z8)
        ((Qb _ (hL.trans (by omega : p ≤ q))).trans mn)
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
  obtain ⟨⟨⟨z4, hL, hforce, hheadCut⟩, hf⟩, r4⟩ := a6
  intro xs ys ⟨a8, ht, c1⟩ hv a7 hw b0
  have h9 : xs = b.minimum := bandCoordinates_eq_of_fixed a8 hf
  subst xs
  have o1 := c1.trans hr
  obtain ⟨p, a, q, e, rfl⟩ : ∃ p a q e, ys = [(p, a), (q, e)] := by
    cases ys with
    | nil => simp at o1
    | cons first ys =>
      obtain ⟨p, a⟩ := first
      cases ys with
      | nil => simp at o1
      | cons second rest =>
        obtain ⟨q, e⟩ := second
        have he : rest = [] := Q6.mp (by simpa using o1)
        exact ⟨p, a, q, e, by rw [he]⟩
  obtain ⟨k7, s8, hp, n4, ha, c4, mm, hq, w5, he, _⟩ := ht
  have g7 : number (b.minimum ++ [(p, a), (q, e)]) =
      number b.minimum * p ^ a * q ^ e := by
    rw [number_append]
    simp only [number_cons, show number [] = 1 from rfl, Nat.mul_one, Nat.mul_assoc]
  rw [g7] at a7 hw b0
  have v4 : (tailPrimeFloor b.next b.remaining).prod ≤ p * q := by
    rw [hr]
    have o7 : TailFits b.next [(p, 1), (q, 1)] :=
      ⟨k7, s8, hp, n4, by decide, c4, mm, hq, w5, by decide, trivial⟩
    have h := tailPrimeFloor_product_le a0 o7 (r := 2) (Nat.le_refl 2)
    simpa only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one] using h
  obtain ⟨rfl, rfl⟩ := twoTail_exponents_eq_one k7 c4 hp.pos hq.pos ha he v4 hforce a7
  simp only [pow_one] at a7 hw b0
  have r8 : p < q := by omega
  have p8 := primeCoordinates_left hv
  let u := number b.minimum
  let s := divisorSum b.minimum
  have hs : s = ∑ d ∈ u.divisors, d := divisorSum_eq p8
  have hu : 0 < u := number_pos p8.1
  have p7 {r : ℕ} (hr : r.Prime) (d3 : (r, 1) ∈ ([(p, 1), (q, 1)] : Coordinates)) :
      u.Coprime r := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hr p8.1 λ x hx ↦
      ((Qv.mp hv.2).2.2 x hx (r, 1) d3).ne.symm
  have j5 := p7 hp (by simp)
  have j2 := p7 hq (by simp)
  have j3 : (u * p).Deficient := by
    apply b0
    exact Nat.mem_properDivisors.mpr ⟨Qg _ _, ZC
      (Qm hu hp.pos) hq.one_lt⟩
  have r1 : (u * q).Deficient := by
    apply b0
    rw [Nat.mul_right_comm u p q]
    exact Nat.mem_properDivisors.mpr ⟨Qg _ _, ZC
      (Qm hu hq.pos) hp.one_lt⟩
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  have ha : n < T := hw.1
  have j9 : 0 < E := Q5 ha
  have x0 : ∑ d ∈ n.divisors, d = 2 * n + E := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have p4 : p ≤ H := twoTail_head_le_of_certificate hp hq r8 c4 j5 j2 j3 r1
    x0      j9   a7    (by
      dsimp only
      rw [← hs]
      exact hheadCut)
  split at r4
  · omega
  simp only [Bool.and_eq_true, decide_eq_true_eq] at r4
  obtain ⟨⟨⟨⟨⟨hC, hG, fo, f5, g8, hsizeLift, a3, htailCut⟩,
    c6⟩, hdens⟩, k9⟩, n0⟩ := r4
  have ax : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [hs, ← twoTail_sigma hp hq r8 j5 j2]
    exact x0
  have u8 := twoTail_larger_le_of_certificate k7 r8 c0.le hL j9 a7 ax htailCut
  exact twoTail_no_weird_of_prefix_band p8 hv j5 j2 z4 a0 hp hq n4 w5
    k7 p4 u8 r8 j3
    hC hG fo f5 g8 hsizeLift a3 c6 hdens k9 n0 hw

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
  have br : 1 < p + 2 := by omega
  have en : Odd (p + 2) := by
    obtain ⟨i, hi⟩ := ho
    exact ⟨i + 1, by omega⟩
  simp only [threeTailHeadOk, mayBeOddPrime_of_prime hp, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((a7 | g0) | n2) | r4
  · exact closeBelow_of_ranked_minimum_ge en a7
  · exact closedBelow_of_closed (close_nondeficient_squarefree_prefix (by decide) g0) B
  · exact exponentCapOk_closes br en n2
  · exact twoTailBandOk_closes br en r4

/-- The certificate covers all odd heads below the end of its list.
At the first excluded head, three odd floors already exceed the size bound. -/
def threeTailHeadsOk (B : ℕ) (b : Box) (i1 : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let start := twoTailStart b
  let stop := start + 2 * i1.length
  decide (b.remaining = 3 ∧ divisorSum b.minimum < 2 * number b.minimum ∧
    B ≤ number b.minimum * tailMinimum stop 3) &&
  i1.zipIdx.all (λ ⟨hint, i⟩ ↦ threeTailHeadOk B b.slots (start + 2 * i) hint)

theorem threeTailHeadsOk_closes {B : ℕ} {b : Box} {i1 : List (ℕ × ℕ × ℕ × ℕ)}
    (a0 : Odd b.next) (a6 : threeTailHeadsOk B b i1 = true) : b.ClosedBelow B := by
  simp only [threeTailHeadsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at a6
  obtain ⟨⟨hr, c0, a7⟩, hheads⟩ := a6
  rcases b with ⟨ss, next, r⟩
  change r = 3 at hr
  subst r
  let b : Box := ⟨ss, next, 3⟩
  let start := twoTailStart b
  have b7 : Odd (max next (nextThreshold b)) := by
    rcases le_total next (nextThreshold b) with h | h
    · simpa only [ZB h] using nextThreshold_odd b
    · simpa only [ZH h] using a0
  have u2 : Odd start := firstAllowedOdd_odd b7 32
  apply closeBelow_jump_next (stop := start)
  swap
  · intro p a2 f7 hp aa
    have b1 : p < nextThreshold b := by
      by_contra! h
      exact f7.not_ge (firstAllowedOdd_le_prime b7 aa hp (max_le a2 h) 32)
    have c2 := threshold_odd_product_le aa b1 c0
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
  apply closeBelow_jump_next (stop := start + 2 * i1.length)
  · exact closeBelow_of_minimum_ge a7
  · intro p a2 f7 hp aa
    let i := (p - start) / 2
    have hi : start + 2 * i = p := by
      obtain ⟨a, ha⟩ := u2
      obtain ⟨c, hc⟩ := aa
      change start = 2 * a + 1 at ha
      dsimp [i]
      omega
    have nh : i < i1.length := by omega
    have d3 : (i1[i], i) ∈ i1.zipIdx := by
      apply List.mem_iff_getElem.mpr
      refine ⟨i, by simpa using nh, ?_⟩
      simp [List.getElem_zipIdx]
    have g8 := hheads _ d3
    change threeTailHeadOk B ss (start + 2 * i) i1[i] = true at g8
    rw [hi] at g8
    exact threeTailHeadOk_closes hp aa g8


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
    let (i1, rest) ← readThreeTailHints count rest
    some (hint :: i1, rest)

private def readThreeTailHeadPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  | 131 :: 0 :: rest => do
    let (count, rest) ← readVarNat 64 rest
    let (i1, rest) ← readThreeTailHints count rest
    if Odd b.next ∧ threeTailHeadsOk B b i1 = true then some (true, rest) else none
  | _ => (twoTailPruning B).verify b data

def threeTailHeadPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readThreeTailHeadPruning B
  sound := by
    intro b data tail h
    unfold readThreeTailHeadPruning at h
    split at h
    · obtain ⟨⟨count, rest⟩, _, h⟩ := Qa.mp h
      obtain ⟨⟨i1, remaining⟩, _, h⟩ := Qa.mp h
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
    rcases a6 with n2 | i2
    · rw [indexProduct_append]
      refine (Qi (indexProduct_cap (.cons hx hf) hc)
        (coordinate_prod_nonneg done)).trans ?_
      change indexProduct done * indexProduct ((s :: ss).map (exponentCapSlot room)) ≤ 2
      rw [← indexProduct_append]
      exact indexProduct_le_two n2
    · let e := x.2 - s.exponent
      have hp : 0 < s.prime := Q7.trans hx.1
      have f1 : 0 < s.prime ^ e := Qz hp _
      have aq := (cost_pos_and_bound hf).2.1
      change s.prime ^ e * exponentCost ss xs ≤ room at hc
      have s2 : exponentCost ss xs ≤ room / s.prime ^ e :=
        (QF f1).2 (by rw [Nat.mul_comm]; exact hc)
      have he : e ≤ maxIncrement s room := by
        cases h8 : s.fixed
        · simpa [maxIncrement, h8] using
            QS hx.1 ((Qn _ aq).trans hc)
        · simp [maxIncrement, h8, e, hx.2.2.2 h8]
      have dd := Zz.mp i2 e
        (Za.mpr (ZN he))
      let y := (s.prime, s.exponent + e)
      have g8 : index x.1 x.2 ≤ index y.1 y.2 :=
        index_le_of_numericalFit hx (QM hx.2.2.1).ge
      have c2 : indexProduct (done ++ y :: xs) ≤ 2 := by
        simpa only [List.append_assoc, QN] using ih s2 dd
      have t2 : indexProduct (done ++ x :: xs) ≤ indexProduct (done ++ y :: xs) := by
        rw [indexProduct_append, indexProduct_append]
        apply Qi _ (coordinate_prod_nonneg done)
        exact Qy g8 (coordinate_prod_nonneg xs)
      exact t2.trans c2

theorem sharedExponentBudgetOk_closes {b : Box} {B : ℕ} (b9 : 1 < b.next)
    (a0 : Odd b.next) (a6 : sharedExponentBudgetOk B b = true) : b.ClosedBelow B := by
  intro xs ys a1 d2 a7 hw _
  have hf := numericalFit_of_matches b9 a0 a1
  have z0 : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ exponentBudget B b := by
    obtain ⟨j9, _, c2⟩ := cost_pos_and_bound hf
    unfold exponentBudget
    rw [← exponentCapSlots_minimum_eq]
    apply (QF j9).2
    rw [Nat.mul_comm]
    exact c2.trans (by omega)
  have h := sharedExponentBudgetAux_sound hf z0 a6
  change indexProduct (xs ++ ys) ≤ 2 at h
  unfold indexProduct at h
  rw [coordinate_index_eq, divisorSum_eq d2, ← Nat.abundancyIndex] at h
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
    (j0 : qs.prod ≤ z ^ qs.length) :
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
  have w6 (i : Fin qs.length) : 0 < q i + 1 :=
    add_pos_of_nonneg_of_pos (hq i) zero_lt_one
  have ch : 0 ≤ P := Finset.prod_nonneg λ i _ ↦ hq i
  have ck : 0 < D := Finset.prod_pos λ i _ ↦ w6 i
  have nv : 0 < d := Real.rpow_pos_of_pos ck w
  have jf : 0 ≤ w := inv_nonneg.mpr (QT _)
  have hw : (∑ _i : Fin qs.length, w) = 1 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w]
      using mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn : (qs.length : ℝ) ≠ 0)
  have mean_le (f : Fin qs.length → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∏ i, f i) ^ w ≤ ∑ i, w * f i := by
    rw [← Real.finsetProd_rpow Finset.univ f (λ i _ ↦ hf i)]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ (λ _ ↦ w) f
      (λ _ _ ↦ jf) hw (λ i _ ↦ hf i)
  have d6 := mean_le (λ i ↦ q i / (q i + 1))
    (λ i ↦ Z7 (hq i) (w6 i).le)
  have p0 := mean_le (λ i ↦ 1 / (q i + 1))
    (λ i ↦ Z7 ZG (w6 i).le)
  rw [Zi, Real.div_rpow ch ck.le] at d6
  rw [Zi, Finset.prod_const_one, Real.div_rpow ZG ck.le,
    Real.one_rpow] at p0
  have a5   :
      (∑ i : Fin qs.length, w * (q i / (q i + 1))) +
        (∑ i : Fin qs.length, w * (1 / (q i + 1))) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin qs.length, w := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_add, ← add_div, div_self (w6 i).ne', mul_one]
      _ = 1 := hw
  have gy : p + 1 ≤ d := by
    rw [← one_mul d, ← div_le_iff₀ nv, add_div]
    exact (add_le_add d6 p0).trans_eq a5
  have hP : P = (qs.prod : ℝ) := by
    change (∏ i : Fin qs.length, (qs[i.val] : ℝ)) = _
    rw [← Nat.cast_prod (λ i : Fin qs.length ↦ qs[i.val]) Finset.univ,
      Fin.prod_univ_getElem]
  have hD : D = ((qs.map Nat.succ).prod : ℝ) := by
    let shifted (i : Fin qs.length) : ℕ := qs[i.val].succ
    have ar : (∏ i, shifted i) = (qs.map Nat.succ).prod :=
      Fin.prod_univ_fun_getElem qs Nat.succ
    calc
      D = ∏ i, (shifted i : ℝ) := by simp only [D, shifted, q, Nat.cast_succ]
      _ = ((∏ i, shifted i) : ℕ) := (Nat.cast_prod shifted Finset.univ).symm
      _ = ((qs.map Nat.succ).prod : ℝ) := congrArg (λ x : ℕ ↦ (x : ℝ)) ar
  have dh : 0 ≤ (z : ℝ) := QT _
  have og : P ≤ (z : ℝ) ^ qs.length := by
    rw [hP]
    exact_mod_cast j0
  have mo : p ≤ (z : ℝ) := by
    calc
      p ≤ ((z : ℝ) ^ qs.length) ^ w := Real.rpow_le_rpow ch og jf
      _ = (z : ℝ) := Real.pow_rpow_inv_natCast dh hn
  have cy : ((z : ℝ) + 1) * p ≤ (z : ℝ) * d := by
    calc
      ((z : ℝ) + 1) * p = (z : ℝ) * p + p := by rw [add_mul, one_mul]
      _ ≤ (z : ℝ) * p + z := add_le_add_right mo _
      _ = (z : ℝ) * (p + 1) := by rw [mul_add, mul_one]
      _ ≤ (z : ℝ) * d := Qi gy dh
  have p3 := pow_le_pow_left₀
    (Qx (add_nonneg dh ZG) (Real.rpow_nonneg ch w)) cy qs.length
  change (((z : ℝ) + 1) * (P ^ (qs.length : ℝ)⁻¹)) ^ qs.length ≤
    ((z : ℝ) * (D ^ (qs.length : ℝ)⁻¹)) ^ qs.length at p3
  rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow ch hn,
    Real.rpow_inv_natCast_pow ck.le hn, hP, hD] at p3
  exact_mod_cast p3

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
    (j0 : qs.prod ≤ z ^ qs.length)
    (es : 2 * number fs * z ^ qs.length ≤ divisorSum fs * (z + 1) ^ qs.length) :
    ¬ (number (fs ++ qs.map λ q ↦ (q, 1))).Deficient := by
  have hi := (Qc qs.prod es).trans
    (by simpa only [Nat.mul_assoc] using
      Qb (divisorSum fs) (fang_multiplicative_mean j0))
  have a5   : 2 * (number fs * qs.prod) ≤ divisorSum fs * (qs.map (· + 1)).prod := by
    have hc : 2 * (number fs * qs.prod) * z ^ qs.length ≤
        divisorSum fs * (qs.map (· + 1)).prod * z ^ qs.length := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hi
    exact le_of_mul_le_mul_right hc (Qz hz _)
  rw [deficient_iff_divisorSum_lt hv, not_lt, number_append, divisorSum_append]
  change 2 * (number fs * number (exponentOneCoordinates qs)) ≤
    divisorSum fs * divisorSum (exponentOneCoordinates qs)
  simpa only [number_exponentOneCoordinates, divisorSum_exponentOneCoordinates] using a5


private theorem primeCoordinates_of_primes_eq {xs ys : Coordinates}
    (b2 : xs.map Prod.fst = ys.map Prod.fst) (hv : PrimeCoordinates ys) :
    PrimeCoordinates xs := by
  have a9 (cs : Coordinates) :
      (∀ x ∈ cs, Nat.Prime x.1) ↔ ∀ p ∈ cs.map Prod.fst, Nat.Prime p := by simp
  have k8 (cs : Coordinates) :
      cs.Pairwise (λ x y ↦ x.1 < y.1) ↔ (cs.map Prod.fst).Pairwise (· < ·) :=
    Zw.symm
  exact ⟨(a9 xs).mpr (b2.symm ▸ (a9 ys).mp hv.1),
    (k8 xs).mpr (b2.symm ▸ (k8 ys).mp hv.2)⟩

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
  intro xs ys a1 hv a7 hw b3
  unfold oldDecrementTailMeanOk at a6
  obtain ⟨hz, az, hB, a5⟩ := Q4 a6
  let qs := ys.map Prod.fst
  let ds := decrement b.minimum i
  let ys' := exponentOneCoordinates qs
  have fw : ys'.map Prod.fst = ys.map Prod.fst := by
    simp [ys', qs, exponentOneCoordinates, List.map_map, Function.comp_def]
  have cv      : b.minimum.map Prod.fst = xs.map Prod.fst := by
    have matchesPrimes {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
        (ss.map Slot.minimum).map Prod.fst = xs.map Prod.fst := by
      induction h with
      | nil => rfl
      | cons h _ ih => simp only [List.map_cons, Slot.minimum, h.2.1, ih]
    exact matchesPrimes a1.1
  have m2 : PrimeCoordinates (ds ++ ys') := by
    refine primeCoordinates_of_primes_eq ?_ hv
    simp only [List.map_append, ds, decrement_primes, cv, fw]
  have h9 : number b.minimum ∣ number xs := minimum_dvd a1.1
  have p6 : number ys' ∣ number ys := number_exponentOne_dvd a1.2.1
  have bh := Qk (number_pos (primeCoordinates_left hv).1) h9
  have di : 0 < number ys := number_pos (λ p hp ↦ hv.1 p (Qo _ hp))
  have bf := Qk di p6
  have cl : 0 < number ys' :=
    number_pos (λ p hp ↦ m2.1 p (Qo _ hp))
  have c2 : qs.prod ≤ z ^ qs.length := by
    rw [← number_exponentOneCoordinates qs]
    change number ys' ≤ z ^ qs.length
    have hq : qs.length = b.remaining := by simpa [qs] using a1.2.2
    rw [hq]
    by_contra! j7
    apply a7.not_ge
    rw [number_append]
    exact hB.trans (Qj bh ((Zv j7).trans bf))
  have c8 : number (ds ++ ys') ∣ number (xs ++ ys) := by
    rw [number_append, number_append]
    exact Q9 ((decrement_dvd _ _).trans h9) p6
  have b1 : number (ds ++ ys') < number (xs ++ ys) := by
    rw [number_append, number_append]
    exact (Qw az cl).trans_le (Qj bh bf)
  have c3 := not_deficient_of_tail_mean m2 hz c2 (by
    simpa only [qs, List.length_map, a1.2.2] using a5)
  exact c3 (b3 _ (Nat.mem_properDivisors.mpr ⟨c8, b1⟩))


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
  intro xs ys a1 hv a7 _ b3
  have t0 : ys ≠ [] := by
    intro h
    rw [h] at a1
    have := a1.2.2
    simp at this
    omega
  let zs := ys.dropLast
  let last := ys.getLast t0
  have i2 : zs ++ [last] = ys := List.dropLast_concat_getLast t0
  have m3 : last ∈ ys := by
    rw [← i2]
    simp
  have hp : last.1.Prime := hv.1 last (Qo _ m3)
  have he := tailExponentPositive a1.2.1 last m3
  have b4 {y : ℕ × ℕ} (hy : y ∈ zs) : y ∈ ys := List.dropLast_subset _ hy
  have dp : PrimeCoordinates (xs ++ zs) := by
    apply primeCoordinates_left (ys := [last])
    rw [List.append_assoc, i2]
    exact hv
  let ps := zs.map Prod.fst
  let slots := zs.map λ y ↦ (⟨y.1, 1, false⟩ : Slot)
  have o5 : List.Forall₂ Slot.Fits slots zs := by
    change List.Forall₂ Slot.Fits (zs.map λ y ↦ ⟨y.1, 1, false⟩) zs
    rw [List.forall₂_map_left_iff, List.forall₂_same]
    intro y hy
    exact ⟨dp.1 y (Qo xs hy), rfl,
      tailExponentPositive a1.2.1 y (b4 hy), by simp⟩
  have r3 : slots.map Slot.minimum = ps.map (λ q ↦ (q, 1)) := by
    simp [slots, ps, Slot.minimum, List.map_map, Function.comp_def]
  have p2 : number (slots.map Slot.minimum) = ps.prod := by
    rw [r3]
    simp [number, List.map_map, Function.comp_def]
  have b8 : PrimeCoordinates (b.minimum ++ ps.map (λ q ↦ (q, 1))) := by
    rw [← r3]
    simpa only [Box.minimum, List.map_append] using minimum_valid (Zn a1.1 o5) dp
  have m6 := minimum_dvd a1.1
  have w0 : ps.prod ∣ number zs := p2 ▸ minimum_dvd o5
  have z3 : 0 < number xs := number_pos (primeCoordinates_left hv).1
  have z1 : 0 < number zs :=
    number_pos λ y hy ↦ dp.1 y (Qo xs hy)
  have ab := Qk z3 m6
  have x2 := Qk z1 w0
  have ej : last.1 ≤ last.1 ^ last.2 := by
    simpa using Ql hp.pos he
  have ag : ps.prod * last.1 ≤ number ys := by
    rw [← i2, number_append]
    exact Qj x2 (by simpa [number] using ej)
  have q4 : ps.prod * last.1 ≤ z ^ b.remaining := by
    by_contra! j7
    apply a7.not_ge
    rw [number_append]
    exact hB.trans (Qj ab ((Zv j7).trans ag))
  have c1 : ps.length = b.remaining - 1 := by
    simp [ps, zs, a1.2.2]
  have w2 : ps.prod ≤ z ^ ps.length := by
    by_contra! j7
    have dg : z < last.1 := by
      by_contra! na
      apply j7.not_ge
      apply prod_le_power
      intro p hp
      obtain ⟨y, hy, rfl⟩ := Q1.mp hp
      have b9 := (Qv.mp hv.2).2.1.rel_dropLast_getLast hy
      exact b9.le.trans na
    have f1 : z ^ b.remaining = z ^ ps.length * z := by
      have mh : b.remaining = ps.length + 1 := by omega
      rw [mh, pow_succ]
    rw [f1] at q4
    exact q4.not_gt ((Qw j7 hz).trans_le
      (Qb _ dg.le))
  have c3 := not_deficient_of_tail_mean b8 hz w2 (by simpa only [c1] using a5)
  have c8 : number (b.minimum ++ ps.map (λ q ↦ (q, 1))) ∣ number (xs ++ ys) := by
    rw [← r3, number_append, p2, number_append, ← i2, number_append]
    exact Q9 m6 (Qp w0 _)
  have co : number zs < number ys := by
    rw [← i2, number_append]
    have gr : 1 < number [last] := hp.one_lt.trans_le (by simpa [number] using ej)
    simpa using Qf gr z1
  have b1 : number (b.minimum ++ ps.map (λ q ↦ (q, 1))) < number (xs ++ ys) := by
    rw [← r3, number_append, p2, number_append]
    exact (Qj ab x2).trans_lt
      (Qf co z3)
  exact c3 (b3 _ (Nat.mem_properDivisors.mpr ⟨c8, b1⟩))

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
        obtain ⟨js, s8, hp, go, ha, o7⟩ := ht
        obtain ⟨a2, nk⟩ := hf
        simp only [List.length_cons, Nat.succ.injEq] at c1
        simp only [freshSizeLiftOk, Bool.and_eq_true, decide_eq_true_eq] at a6
        obtain ⟨⟨km, hGhi⟩, hok'⟩ := a6
        have f7  : p ≤ hi := by
          by_contra! h
          have f1 := QU (show hi + 1 ≤ p by omega) (ys.length + 1)
          have hh := Qj hb (f1.trans
            (suffixPower_le_number (p := p) (ys := (p, a) :: ys)
              ⟨le_rfl, s8, hp, go, ha, o7⟩))
          rw [number_append] at hB
          exact hB.not_ge (km.trans (by simpa only [c1] using hh))
        let T := divisorSum pre - number pre
        let q := p ^ a
        let next := pre ++ [(p, a)]
        have hq : p ≤ q := by simpa [q] using Ql hp.pos ha
        have w6 : 1 ≤ q := hp.one_lt.le.trans hq
        have hn : number next = number pre * q := by simp [next, q, number]
        have u0 : T * q ≤ divisorSum next - number next := by
          have a5 : divisorSum next = divisorSum pre * powerSum p a := by
            simp [next, divisorSum]
          rw [hn, a5, show T = divisorSum pre - number pre from rfl, Nat.sub_mul]
          have k6 : q ≤ powerSum p a := by
            cases a <;> simp [q, powerSum]
          exact Zr (Qb _ k6) _
        have ce : base * lo ≤ number next := by
          rw [hn]
          exact Qj hb (a2.trans hq)
        have s7 : total * lo ≤ divisorSum next - number next :=
          (Qj hs (a2.trans hq)).trans u0
        have du : T ≤ divisorSum next - number next := by
          simpa using (Qb T w6).trans u0
        have r7 : number next ≤ 2 * (divisorSum next - number next) := by
          calc
            number next = number pre * q := hn
            _ ≤ 2 * T * q := Qc q d6
            _ ≤ _ := by simpa only [Nat.mul_assoc] using Qb 2 u0
        have dw : p * G + 2 * C ≤ T + 1 :=
          (Qe                   (Qc                   G f7) _).trans
            (hGhi.trans (Qe hs 1))
        have dv : number pre + 2 * C ≤ (p + 1) * T + 1 := by
          have pc : 4 * T ≤ (p + 1) * T := Qc T (by omega)
          change 2 * C ≤ T at f5
          change number pre ≤ 2 * T at d6
          omega
        simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨dw, dv⟩, ?_⟩
        apply ih (P := p + 2) (by omega) o7 nk c1
          (by simpa only [next, List.append_assoc, QN] using hB)
          ce s7 (f5.trans du) r7 hok'

private theorem fixed_core_eq {ss : List Slot} {xs : Coordinates}
    (o5 : List.Forall₂ Slot.Fits ss xs)
    (e7 : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction o5 with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have he : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (e7 s (by simp))).symm
    simp [he, ih (λ t ht ↦ e7 t (Qh _ ht))]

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
  have i7 := paletteModulus_dvd_of_matches a1
  simp only [boundedTailPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at a6
  obtain ⟨⟨⟨⟨⟨⟨e7, c6⟩, hliftlow⟩, hlowmod⟩, hP, a0, hG, hC, hCm, k5, f5,
    d6⟩, k9⟩, d4⟩ := a6
  have he := fixed_core_eq a1.1 e7
  change xs = b.minimum at he
  subst xs
  let data := buildCentralCover (b.minimum.take k)
  have m9 := primeCoordinates_left hv
  obtain ⟨a4, b6, g6⟩ :=
    prefixCoverFromData m9 c6 k5 hC hG hliftlow k9
  have hT := properSum_of_validCoordinates m9
  have a3 : knownTailLiftOk data.low G b.minimum ys = true :=
    freshSizeLiftOk_sound hP a1.2.1 (tailPrimeFloor_correct a0 a1.2.1 _)
      (by rw [tailPrimeFloor_length, a1.2.2]) a7 le_rfl le_rfl f5 d6 d4
  have g5 := (lowDensityOk_sound b6 hliftlow).mono g6
  have f8 := knownTailLiftOk_sound hv hC hG (hT.symm ▸ f5) g5 (hT.symm ▸ a4) a3
  have f3 : number b.minimum ∣ number (b.minimum ++ ys) := by
    rw [number_append]
    exact Qg _ _
  have b4 := properDivisors_subset_of_dvd hw.1.pos f3
  apply hw.2
  rw [divisorSum_eq hv] at i7
  apply pseudoperfect_of_central_and_modulus hw.1
    (hCm.trans (Qk hw.1.pos f3)) f8 _ i7.1 i7.2
  intro x hx ai
  obtain ⟨s, bk, a5⟩ := lowModulusOk_sound b6 hlowmod x hx ai
  exact ⟨s, bk.trans (g6.trans b4), a5⟩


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
  have h0 : 0 < M := Nat.div_pos (Qk hS (QQ _ _))
    (Nat.gcd_pos_of_pos_left _ hS)
  have he : A * t ≡ A * r [MOD S] :=
    Nat.ModEq.add_right_cancel' E
      ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm)
  have i7 : t ≡ r [MOD M] := he.cancel_left_div_gcd hS
  have oz : L % M < M := Nat.mod_lt _ h0
  have a5 : L % M ≤ r % M + M := by omega
  have iy : t ≡ r % M + M [MOD M] := by
    calc
      t ≡ r [MOD M] := i7
      _ ≡ r % M + 0 [MOD M] := by simpa using (Nat.mod_modEq r M).symm
      _ ≡ r % M + M [MOD M] := Nat.ModEq.rfl.add (Nat.modulus_modEq_zero.symm)
  have b4 : t - L ≡ r % M + M - L % M [MOD M] :=
    iy.sub hL a5 (Nat.mod_modEq L M).symm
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
    obtain ⟨hq, he, d7, h8⟩ := hx
    obtain ⟨k, hk, e4, f6⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Qm (Qz (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, e4]
      rw [← he, ← QM d7, ZM]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have p5 : extra = 0 := by dsimp [extra]; rw [h8 hf]; simp
            rw [p5, pow_zero] at h
            exact (hp.ne_one (Zs.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (QR hs).mp (hp.dvd_of_dvd_pow h) with h | f0
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, f0.symm⟩
      · obtain ⟨t, ht, y6, b2⟩ := f6 p hp h
        exact ⟨t, Qh _ ht, y6, b2⟩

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
  have ib : (u : ℚ) ≤ 2 * ((∑ d ∈ u.properDivisors, d : ℕ) : ℚ) := by
    by_contra! hh
    nlinarith [Qx (ZL.mpr hr) (show (0 : ℚ) ≤ u by positivity),
      mul_pos (Zc.mpr hh) hs]
  exact_mod_cast ib

private theorem odd_number_of_factors {xs : Coordinates}
    (h : ∀ x ∈ xs, Odd x.1) : Odd (number xs) := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    rw [number_cons]
    exact (h x (by simp)).pow.mul (ih λ y hy ↦ h y (Qh _ hy))

private theorem odd_of_fits {ss : List Slot} {xs : Coordinates}
    (a8 : List.Forall₂ Slot.Fits ss xs) (h : ∀ s ∈ ss, Odd s.prime) :
    ∀ x ∈ xs, Odd x.1 := by
  induction a8 with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    intro y hy
    rcases Q2.mp hy with rfl | hy
    · exact hx.2.1 ▸ h s (by simp)
    · exact ih (λ t ht ↦ h t (Qh _ ht)) y hy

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
  refine Q1.mpr ⟨e / M, Za.mpr (ZN
    (Nat.div_le_div_right hC.le)), ?_⟩
  exact Nat.mul_div_cancel' hM

private def cofactorResiduesOk (A S L H : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | e :: o4, r :: residues =>
    let M := S / Nat.gcd S A
    decide (S ∣ A * r + e ∧ H < L + ((r % M + M - L % M) % M)) &&
      cofactorResiduesOk A S L H o4 residues
  | _, _ => false

private theorem cofactorResiduesOk_excludes {A S L H t : ℕ} {o4 residues : List ℕ}
    (hS : 0 < S) (hL : L ≤ t) (hH : t ≤ H)
    (a6 : cofactorResiduesOk A S L H o4 residues = true) :
    ∀ e ∈ o4, ¬ S ∣ A * t + e := by
  induction o4 generalizing residues with
  | nil => simp
  | cons pa o4 ih =>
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
    k9⟩, d4⟩, hresidue⟩ := a6
  have h9 := primeCoordinates_left hv
  have m9 := minimum_valid a1.1 h9
  have hm : 0 < m := number_pos m9.1
  have hu : 0 < u := number_pos h9.1
  have hn : 0 < n := hw.1.pos
  have gt : Odd n :=
    odd_number_of_factors λ x hx ↦ (List.mem_append.mp hx).elim
      (odd_of_fits a1.1 (λ s hs ↦ (e3 s hs).1) x)
      (odd_of_residue_tail a1.2.1 x)
  obtain ⟨a4, b6, g6⟩ := prefixCoverFromData m9 c6 hpreT hC hG d5 k9
  have cf : (∑ d ∈ m.properDivisors, d) = T := properSum_of_validCoordinates m9
  have g5 : DenseLowSums m.properDivisors C G := (lowDensityOk_sound b6 d5).mono g6
  obtain ⟨extra, am, cj, f6⟩ := residue_number_of_fits_mul a1.1
  change u = m * extra at cj
  have er : m ∣ u := ⟨extra, cj⟩
  have b4 := properDivisors_subset_of_dvd hu er
  have fm := properSum_of_validCoordinates h9
  have av : T ≤ divisorSum xs - u := cf ▸ fm ▸ Qq b4
  have r7 : u ≤ 2 * (divisorSum xs - u) :=
    fm ▸ properSum_ratio_of_dvd hm hu er cf.symm d6
  have j8 (q : ℕ) (hp : q.Prime) (hd : q ∣ extra) :
      q ∣ m ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] m).divisors, d) + 1 := by
    obtain ⟨s, hs, h8, f0⟩ := f6 q hp hd
    obtain ⟨he, d1⟩ := (e3 s hs).2.resolve_left (by simp [h8])
    have dy : (q, s.exponent) ∈ b.minimum := by
      exact Q1.mpr ⟨s, hs, by simp [Slot.minimum, f0]⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨f4, hq, e5, e4⟩ := erase_coordinate m9 dy
    have u7 : PrimeCoordinates rest := f4
    have q7 : ¬ q ∣ number rest := e5
    change m = number rest * q ^ s.exponent at e4
    have hc : ordCompl[q] m = number rest := by
      rw [e4, Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq q7]
    constructor
    · rw [e4]
      exact QI (ZD q he.ne') _
    · rw [hc, ← divisorSum_eq u7]
      simpa only [Slot.minimum, f0] using d1
  have dc : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [cj]
    exact cover_mul_existing_prime_factors hm am hG (cf.symm ▸ f5)
      (cf.symm ▸ a4) g5 j8
  have a3 : knownTailLiftOk C G xs ys = true :=
    freshSizeLiftOk_sound hP a1.2.1 (tailPrimeFloor_correct a0 a1.2.1 _)
      (by rw [tailPrimeFloor_length, a1.2.2]) a7 (Qk hu er) av
      (f5.trans av) r7 d4
  have f8 := knownTailLiftOk_sound hv hC hG (fm.symm ▸ f5.trans av)
    (g5.mono b4) dc a3
  have y7 : n = m * (extra * number ys) := by
    change number (xs ++ ys) = _
    rw [number_append]
    change u * number ys = _
    rw [cj, Nat.mul_assoc]
  have bz : m ∣ n := ⟨_, y7⟩
  have pp : C ≤ n := hCm.trans (Qk hn bz)
  have gf := properDivisors_subset_of_dvd hn bz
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
    have h1 := (QQ S (2 * m)).trans e7
    have h2 : Nat.gcd S (2 * m) ∣ 2 * n := by
      rw [y7, ← Nat.mul_assoc]
      exact Qp (Zd _ _) _
    simpa using Z1 h1 h2
  have an        : HasSubsetSum n.properDivisors E := by
    by_cases r5 : E < C
    · by_cases hb : (subsetBits data.seed).testBit E = true
      · obtain ⟨ds, f9, hs⟩ := testBit_subsetBits b6 hb
        exact ⟨ds, f9.trans (g6.trans gf), hs⟩
      · have ie := mem_cofactorHoles hE r5 hM (odd_excess_mod_four gt e7)
          (Bool.eq_false_of_not_eq_true hb)
        let t := extra * number ys
        have hL : floors.prod ≤ t :=
          (tailPrimeFloor_product_le a0 a1.2.1 a1.2.2.ge).trans
            (Qr _ am)
        have hH : t ≤ (B - 1) / m := by
          apply (QF hm).mpr
          change n < B at a7
          have d7 : n ≤ B - 1 := by omega
          rwa [y7, Nat.mul_comm] at d7
        have z7 : S ∣ 2 * m * t + E := by
          rw [Nat.mul_assoc, ← y7]
          exact e7
        exact (cofactorResiduesOk_excludes hS hL hH hresidue E ie z7).elim
    · change Covered n.properDivisors C (total - C) at f8
      exact f8 E (by omega) (by dsimp only [E]; omega)
  obtain ⟨ds, f9, hs⟩ := an
  apply hw.2
  refine ⟨hn, n.properDivisors \ ds, Finset.sdiff_subset, ?_⟩
  have a5 := QL (f := λ d : ℕ ↦ d) f9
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
    (b3 : ∀ d ∈ n.properDivisors, d.Deficient)
    (o5 : ∀ s ∈ ss, Slot.Fits s (s.prime, n.factorization s.prime)) (b9 : 2 < next)
    (j4 : n.primeFactors.card = ss.length + remaining)
    (cp : (ss.map Slot.prime).Pairwise (· < ·))
    (ct : n.primeFactors.filter (· < next) = (ss.map Slot.prime).toFinset) :
    n.Pseudoperfect := by
  let tailPrimes := n.primeFactors.filter (next ≤ ·)
  have memSmall (p : ℕ) : p ∈ ss.map Slot.prime ↔ p ∈ n.primeFactors ∧ p < next := by
    rw [← List.mem_toFinset, ← ct, Zx]
  have memLarge (p : ℕ) : p ∈ tailPrimes.sort ↔ p ∈ n.primeFactors ∧ next ≤ p := by
    simp only [tailPrimes, Finset.mem_sort, Zx]
  have gh    : n.primeFactors.sort = (ss.map Slot.prime) ++ tailPrimes.sort := by
    apply n.primeFactors.sortedLT_sort.pairwise.eq_of_mem_iff
    · refine Qv.mpr ⟨cp, tailPrimes.sortedLT_sort.pairwise, ?_⟩
      intro p hp q hq
      exact ((memSmall p).mp hp).2.trans_le ((memLarge q).mp hq).2
    · intro p
      rw [Finset.mem_sort, List.mem_append, memSmall, memLarge]
      constructor
      · intro hp
        by_cases b1 : p < next
        · exact Or.inl ⟨hp, b1⟩
        · exact Or.inr ⟨hp, ZQ b1⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  let xs : Coordinates := ss.map (λ s ↦ (s.prime, n.factorization s.prime))
  let ys : Coordinates := tailPrimes.sort.map (λ p ↦ (p, n.factorization p))
  have d2 : primeCoordinates n = xs ++ ys := by
    simp only [primeCoordinates, gh, List.map_append, List.map_map, Function.comp_def, xs, ys]
  have b8 : PrimeCoordinates (xs ++ ys) := by
    rw [← d2]
    exact ⟨λ x hx ↦ (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  have e3 : List.Forall₂ Slot.Fits ss xs := by
    change List.Forall₂ Slot.Fits ss (ss.map λ s ↦ (s.prime, n.factorization s.prime))
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact o5
  have a3    : TailFits next ys := by
    apply tailFits_of_sorted b9 _ _ (Qv.mp b8.2).2.1
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Q1.mp hx
      exact ((memLarge p).mp hp).2
    · intro x hx
      have d3 : x ∈ primeCoordinates n := d2.symm ▸ Qo xs hx
      exact ⟨(primeCoordinates_prime_pos d3).1, primeCoordinates_odd ho d3,
        (primeCoordinates_prime_pos d3).2⟩
  have r9 : ys.length = remaining := by
    have c1 := primeCoordinates_length n
    rw [d2, List.length_append, j4] at c1
    have h9 : xs.length = ss.length := by simp [xs]
    omega
  have e4 : number (xs ++ ys) = n := by
    rw [← d2]
    exact primeCoordinates_prod ho.pos.ne'
  by_contra w8
  exact root xs ys ⟨e3, a3, r9⟩ b8 (e4.symm ▸ hn)
    (e4.symm ▸ ⟨ha, w8⟩) (e4.symm ▸ b3)

end OddWeirdSubproblems


namespace OddWeirdSubproblems

theorem primeFactors_filter_eq_of_odd_le17 {n next : ℕ} {ps : List ℕ}
    (ho : Odd n) (b9 : next ≤ 17)
    (d3 : ∀ p ∈ ([3, 5, 7, 11, 13] : List ℕ), p < next → (p ∣ n ↔ p ∈ ps))
    (bo : ∀ p ∈ ps, Nat.Prime p ∧ p < next ∧ p ∈ ([3, 5, 7, 11, 13] : List ℕ)) :
    n.primeFactors.filter (· < next) = ps.toFinset := by
  ext p
  simp only [Zx, Nat.mem_primeFactors, ne_eq, List.mem_toFinset]
  constructor
  · rintro ⟨⟨hp, c8, _⟩, b1⟩
    have el : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr c8)
    have h2 := hp.two_le
    have ou : p < 17 := lt_of_lt_of_le b1 b9
    have c9     : p ∈ ([3, 5, 7, 11, 13] : List ℕ) := by
      have : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
        interval_cases p
        all_goals first
          | exact absurd rfl el
          | exact absurd hp (by decide)
          | omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    exact (d3 p c9 b1).mp c8
  · intro bq
    obtain ⟨hp, b1, c9⟩ := bo p bq
    exact ⟨⟨hp, (d3 p c9 b1).mpr bq, ho.pos.ne'⟩, b1⟩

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
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro jc jb
  have cert1007 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) := box_closedBelow_iff_raw.mpr jc
  have cert1054 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩],21,4⟩ : Box).ClosedBelow (10 ^ 21) := box_closedBelow_iff_raw.mpr jb
  have cert1003 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨191,1,true⟩],883,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      35 129 0x301000569010201000635010b4b010981040100050009310108ef020300053601ee0402000400060e010e34010d2601061801020300800400072801ad04010000020302030600030303030600020300800303061800060a01910401000000000203088b0401000007ff020000020307fe04020000010600812000410101000100
      (by decide) ⟨441, rfl⟩ (by decide +kernel)
  have cert1004 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨191,1,true⟩],759,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1003 (.nil))
      34 121 0x203008004000933010b560100000b9704000508010b960200093d010512010737010c3101000100051501ad040103000a15010a9f02000508010a9e0402000500090e0103030303060002030080020306000e00051301d90401030008130109b7020005080109b60402000002030203060b00400101000100
      (by decide) ⟨379, rfl⟩ (by decide +kernel)
  have cert1005 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨191,1,true⟩],655,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1004 (.nil))
      32 220 0x20303030007019201118b0407270a271f0104032e0203060c051100051801c5040300000306000701c701109104088905000529010888020009018b01084d010501a1010ef902000002030ef80407c70c0005240107bc040404000724010f62010dfb04078b0500062201fd0100083e010203060003030203060900061c01f30406bb0400061c01b904030004000e2401d50406ab0400062401aa010007240180030306000203020300800b000718019f04069304000618018f0403000002060005140102030c8504068502010002030682040310003b0101000100
      (by decide) ⟨327, rfl⟩ (by decide +kernel)
  have cert1006 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨191,1,true⟩],559,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1005 (.nil))
      32 196 0x203008004000743010d3d0120f50200053d0120f40410bf0500053d0110ba040400050006080108019b010a018d0107018701020100072301178702000523011786040bc9020600053201c30404000400056601075e010016830300052a0116820401040a011c2b0f0d04081808080c04011014000528010b810200062801000014a3020000020314a204010502090913090b050b085c06030e05010002030a910404002500070601030303030005080100800203060002030303060b003c0101000100
      (by decide) ⟨279, rfl⟩ (by decide +kernel)
  have cert1008 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨173,1,true⟩],1249,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      33 140 0x10600810400052001bb0100084601052c010526010301000b26010c8d0200062601083a010c5b0102030080000500061201f30100081201020306000400051e01eb04010004000608010f2f01050d01d3040100000bcd0700062501cc040200051d01030306000303020306000203008003030600010600810b8f02000002030b8e040221003f0101000100
      (by decide) ⟨624, rfl⟩ (by decide +kernel)
  have cert1009 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨173,1,true⟩],1109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1008 (.nil))
      35 137 0x203030300097c010ec7020300050e01c601000761010526010eb50401000500075b01010600810400051201f904010004000e2001cf0401000400060e010533010203060300051f010831010d91040100000cfb020900052401fa0402000002030080020a00050c0102030600030500050601020303030600000002030ccf04010e00450101000100
      (by decide) ⟨554, rfl⟩ (by decide +kernel)
  have cert1010 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨173,1,true⟩],999,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1009 (.nil))
      31 174 0x303000011f3060005620111f20408ff020600053f01f904040300070182010c060106018f01052b0100000200053001ff0420070b260305090707102b0104010e050100020308bf04031a0008190102010005130110b5020005190110b40402000003030800062c01020306000ff10600061101f004020000010600810fb30b00061901b201000e190100000f9f04000508010f9e040200000203008002030600030303030613003c0101000100
      (by decide) ⟨499, rfl⟩ (by decide +kernel)
  have cert1011 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨173,1,true⟩],885,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1010 (.nil))
      33 172 0x203020008019101188302000523011882040c8705000523010c810404000500063f01076e0117810200053f011780040bc90500053f010bc00404000500060e010e3d010d2f01062101000013ed0400052f0113ec0409fd0500062f01f60100062f010203060003030600070801800303060400061b01d50100061b01d40409b10400061b01aa040400000203000012b3020000020312b204099d0201000203099904041e003d0101000100
      (by decide) ⟨442, rfl⟩ (by decide +kernel)
  have cert1012 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨173,1,true⟩],773,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1011 (.nil))
      30 177 0x203008004000801c6010080020006320131d1041804000601830118e8020008320106018101074f010a490107510124d90412af050005230112ac04030005000d3101239f0200054f01239e0411db0500052e0111cf04040005000b0e01030100062601800100063f010000000002031dcf040eed0b000521010ee704030400082101020300001b9502000002031b94040dcd02010002030dca04040000021c0005060103030203060500380101000100
      (by decide) ⟨386, rfl⟩ (by decide +kernel)
  have cert1013 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨173,1,false⟩],175,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1012 (.nil))
      25 176 0x20317c30b9a008202030ecdd40b9a008211000601ae010c290103b6d70401dbb1070005270101dbab0300087c01020100057c0102030603000956017a9b043d8f0500051b013d8d04030400063e016899020005230168980434910500052301348c04040400093b01051b0150f3020000020350f20428bb0c0005180128b904040400051801000000020348f70424c1020100020324bb04030000020300800303060003030303062200300101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
  have cert1014 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨163,1,true⟩],1699,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      35 165 0x108902000508011088040204000925010742010fe70200062501e60100092501d90401030008590106000303000565010fbf0200063101be04020300071a01b701000648010303060300060a0199040100000500050d0195040100000f930700060d0192040200000f8507000508010f840402040006240102030080000500061001f9010006100102010005120102030ee304010000020300800303060f00420101000100
      (by decide) ⟨849, rfl⟩ (by decide +kernel)
  have cert1015 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨163,1,true⟩],1569,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1014 (.nil))
      35 152 0x20302030080000700063401e90401000011d90700061501d8040203000b2701b50100062701b404020300071201082501a10100082f0103030600119702070005100196040203000c2c0111870401000500061201fd04010000020300800900091001c9040100000303020800081d01b90401000010b7020800051001b60402000002030303060000000203108b04011300430101000100
      (by decide) ⟨784, rfl⟩ (by decide +kernel)
  have cert1016 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨163,1,true⟩],1453,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1015 (.nil))
      33 162 0x149b020300050a019a040203000614011487040100050007018e0100800200072201e30401000003030203060a00086c01060a01b5040100000500051301af010006500103030600139506000508011394020008170106000106008112d7020900051201d6040200000203020300800b00070a01c30100090a01a7040100000000020312990401000e000508010301000b08010203008002030607003e0101000100
      (by decide) ⟨726, rfl⟩ (by decide +kernel)
  have cert1017 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨163,1,true⟩],1321,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1016 (.nil))
      31 211 0x51401c9040cab0400061401a404030300061c0118a7040c970500051c010c930200063c010b2001fb040bbf0400062001bd04030000030302080007670100000200051b01c5040ba70400061b01a20403030006720116a3020005230116a2040b9302010002030b9104040e00092a0105110115b3020005110115b2040200000303000014ff0c00061d01fe040200040005080103030600020300800203060014dd0e00062101dc040200051901030306000400051101ad040100000203000014a1020000020314a004021400390101000100
      (by decide) ⟨660, rfl⟩ (by decide +kernel)
  have cert1018 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨163,1,true⟩],1219,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1017 (.nil))
      30 276 0x63001030300001df30600062c01f204450b19080a1501031a1201041902080910051400051d01f90404000400073c011da702000517011da6040ed50500061701d3040400001cbd0700055d011cbc040e9f05000528010e9e0200085d01067f01030100077901071801d3040dad0400061801a90100071801000100051d01b70100091d019b04030004000747011a8f0200056c011a8e040d9d0500051c010d8704040400061c010203060300062801d9040cf90400065001ec0403000400050e010301000506010203060002030080000000000203199b040b0904030f0a08060911080e0909072c040112052500051701cd0403000018d5020000020318d4040cab02010002030caa04041a00390101000100
      (by decide) ⟨609, rfl⟩ (by decide +kernel)
  have cert1019 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨163,1,true⟩],1111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1018 (.nil))
      27 263 0xc01b1012aa90200051b012aa80415970500051b011594020008590129a1020005210129a00414d7050005210114d002000621010301000673010025cd0300051d0125cc0412eb0500061d01e601000a380124a70200051b0124a604129d0500051b011293020008690123ab0200053d0123aa0411db0500061a01d50404000005000a6801229b04119b0500054c01118d0200084c010600020006480120ff020300052901fe040513031302110817011b190b01010806100112051600051801bf0404000003030700061c01209d04108f0500051c01108e040300000303020300800000000002031f95040fcd02010002030fca04030000020300800303062900320101000100
      (by decide) ⟨555, rfl⟩ (by decide +kernel)
  have cert1020 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨163,1,true⟩],1021,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1019 (.nil))
      28 236 0xc01c9014a9d02000543014a9c04258f0500051801258e040400050009510148f50424c10500052b0124ba040304000c6c010301000966013f9502000541013f94041fd105000526011fca0404000003030303060b000b3b01063d0137f5041bfd0500051b011bfa040300050005450132ad020005450132ac04199d05000522011996040404000622010203060300051a0100000000020330e10418b10b0005230118b0040304000523018003030600030300002eaf0b00051b012eae0417990500051b01179704040000020300002d8702000002032d860416c7020100020316c304041f00330101000100
      (by decide) ⟨510, rfl⟩ (by decide +kernel)
  have cert1021 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1020 (.nil))
      31 261 0x20314f40cc70082020300000c000a420104eca30300051f0104eca20402b6970700051f0102b69104040006000501cd010394ad03000529010394ac0401caa1070005280101ca96030008018c01030100092b0101bdf5020400052701bdf4045efd0500054a015efa02000665010601810102030603000b59010186e7040d0204062c05021015040f110c050100020343b31800061801063501768b043b870500051b013b850200073501006c970300053d016c960436a30500051a01368b04040400061a010000000002035ced042ec10b000523012eb604030000020300800203060003030000539f0200000203539e0429d5020100020329cf04042700390101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
  have cert1022 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨157,1,true⟩],2241,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      36 159 0x50a01dd0401000400061201d3010008018501092501bd0100052501b90100062501b804020004000b6e01020306000400050d01a104010000139d07000615019c0402000400094901138d0200050d01138c0402000012f50800061501f4040203000a1f0112ed020300050a01ec04020300072401e5040100040006100107080103030600020300800203008000000000020312cd04011600430101000100
      (by decide) ⟨1120, rfl⟩ (by decide +kernel)
  have cert1023 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨157,1,true⟩],2087,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1022 (.nil))
      34 164 0x70e01064901091501159d0200050801159c020008650103030603000714010080000300061201ff04010300064901091001f304010300084c01050d01e90401000014db0700060d01da0100050d01cf0100060d01ce0402000014b50700061501b40100061501008002030600148d0800050801148c040300050b010203060013fb020700050a01fa040200000000020313e50401000002030303061400400101000100
      (by decide) ⟨1043, rfl⟩ (by decide +kernel)
  have cert1024 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨157,1,true⟩],1953,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1023 (.nil))
      33 162 0x20300800400070601055901055b01fd0100063301fc01000572010540010303020300800600070a01ef040100000500051101e70401000400053f0116d70200060d01d60402000016cb0700061b01ca01000d1b018003030600169f0700050801169e040300050f01020306000203000015f10a00061301f00402000003030303060015d10d00060d01d00402000015cd020000020315cc04021000410101000100
      (by decide) ⟨976, rfl⟩ (by decide +kernel)
  have cert1025 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨157,1,true⟩],1813,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1024 (.nil))
      33 139 0xa2a011ab50401040007740107018801091001c10100097001060a01af04010300071401a304010004000f5c01199d0401000500064801072c0118df0200061301de01000613010303060018bf020700051601be0402000400051c01030100051401061a01188904010000020302030600020300800203008000000000020317dd04011e003d0101000100
      (by decide) ⟨906, rfl⟩ (by decide +kernel)
  have cert1026 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨157,1,true⟩],1693,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1025 (.nil))
      32 258 0x64d011ef70200062801f6040f0a020b06080f040c01020e0f100d0b180112051600051701bb040400001eed07000525011eec040fbb05000525010fb602000b40010778011df10200061b01f0040ef90400061b01f801000840011dc102000525011dc0040ee10500062501e00404000400054601020306000303020306001ce50c00061b01e4040eb70400061b01b20100061b0100001ccb04000523011cca040ea702010002030ea5040400000203030306000203008000001be71e00060d01e6040200001bd7020800050e01d604020000010600810900050e01cf0401000003030000000002031ba1040100001afd02000002031afc04021e003d0101000100
      (by decide) ⟨846, rfl⟩ (by decide +kernel)
  have cert1027 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨157,1,true⟩],1573,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1026 (.nil))
      29 228 0x30302000a220125b90412df0500062201dc0100164201249b04129d0500052001128d0200092001077a01052201c90411e90400062201e404030300065a0103030603000552010601900123990411db0500062101cc040303000c5b0122dd0200061701dc0411bd0400061701ae0404000022b1070005230122b004119b050005230111980404000002030080020306000106008120e31400062101e20410b30400062101b1040400000303020306000203000020a5021200051401a40410950400061401920404000000000203209704108f0201000203108b04031700390101000100
      (by decide) ⟨786, rfl⟩ (by decide +kernel)
  have cert1028 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨157,1,true⟩],1473,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1027 (.nil))
      31 218 0x30302030605000601cc010d01dc012e8d0417890500051b0117860200086f012def02000002032dee0416fb0c00061a01f70404000002030303060a00051e012cd70416ad0500051e0116ab0200081e0106000303000734012a9304158b0500051c0115890200061c010a6d0129b10414e1020600052301d801000c230128a70423010a1507150310081810010c05010002031493170006180106320127e50413f50500063201f204030004000508010301000f0801020306000203008000000000020326850413850201000203138204031c00390101000100
      (by decide) ⟨736, rfl⟩ (by decide +kernel)
  have cert1029 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨157,1,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1028 (.nil))
      27 271 0x801bd0142a3040a02230a0808090e2f21040804010e1200057501219104030400093b010901a8013b89041dd10500051b011dc4020008019001388f0200052b01388e041c890500055d011c87040404000601a5010838010203060300054d01369b0200053201369a040621021001072009040b08080804041200070194011b8d0200062301030306030007650133e5020300051801e40419f70400061801f2040403000a300133910419e30500061801c80403000003060007180132e90419b5050005180119b40200061801061a0131f3041983020600052901f90403000002030080000000000203309704090e30011017060205010a0107081001100501000203188b04032c00310101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)
  have cert1030 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨157,1,true⟩],1281,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1029 (.nil))
      26 308 0x20300007ce50600051d017ce4043e04000602aa013eb202000a01890175fb0200056c0175fa042c090c1b140c10010f010906080404011014000501a5013afd0200085d01020306000305000720016e810437830500052001378002000820010301000501b90106540168e30434b50500051d0134b104030400081d0165cb0200051d0165ca0432f90500051d0132e502000a1d015d9502000546015d94042edd05000546012eca0404000500076701000002035bf3040d09210f10050408060908050316090110011205010002032df9040300000303000058ad2b00051b0158ac042c990500051b012c96040400000203000048ed0c0005230148ec0424b7050005230124b60404000003030203060002030080000044df020000020344de0422b9020100020322af040427002f0101000100
      (by decide) ⟨640, rfl⟩ (by decide +kernel)
  have cert1031 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1030 (.nil))
      27 217 0x203128f0da400820203169cc213bf0082000000000fe98b020009a902030fe989040100020307f4c5290008170106bbf104039e870700051701039df8040300000700053e01ba9b0401dd930600062901dd8d0200084a0103010009650103030200062301029397040189d707000522010189cb04030006000644010c1b01e8970474930500051b01748b0403000500072901052d01bcd5045ec10500052d015eaa0403000500050e01020100050601030306000203008000000181eb02000002030181ea0440f7020100020340f504042100310101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
  have cert1032 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨149,1,true⟩],3825,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      36 133 0x75d01065701055101209d0200050801209c04020005000e44010922011ff50200060d01f4040200001fe10700063d01e00100083d0106060103010007370106010009290102030303060500062b01c704010000010600811fbb020c00051a01ba0402000002030080020306000303020300800000000002031fa104011d00430101000100
      (by decide) ⟨1912, rfl⟩ (by decide +kernel)
  have cert1033 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨149,1,true⟩],3679,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1032 (.nil))
      35 110 0x203020300081c01df0100051c01080601084601061201b704010000020600055201070a01af0401030006480121a7040100000303020900071a01061201061401051c010a0e0105060103030600020300800203060003030203008000000000020320bf04011c00410101000100
      (by decide) ⟨1839, rfl⟩ (by decide +kernel)
  have cert1034 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨149,1,true⟩],3541,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1033 (.nil))
      36 145 0x2030200051501c10100061501c004020004000578010303060023ad060005080123ac0402000500072c010301000a26010663010a3701e10100054f01070601020100053101030100083301bd0401000022b5020800050e01b404020000010600810900051801ab0401000002060005180102030080020500051001020322810401000003030303060d00440101000100
      (by decide) ⟨1770, rfl⟩ (by decide +kernel)
  have cert1035 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨149,1,true⟩],3391,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1034 (.nil))
      34 134 0x25dd0200061b01dc0100091b01094d01258b0200050801258a0200085a01030100053201096901061401d1010006140103010005530100000000020324c704010a000a2801030100053d0123fd0200060d01fc0402000023f30700061501f201000c150123df020005080123de04020000020300800203060002030303061300400101000100
      (by decide) ⟨1695, rfl⟩ (by decide +kernel)
  have cert1036 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨149,1,true⟩],3253,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1035 (.nil))
      34 138 0x51301930401000400075c0128010006340128010005340127e70200062701e60100076b01063c0105300100000200050d01910401000027850700050d0127840402000026f70800063701f60402000400051a010535010d0601090801052101008002030600269b0200000203269a040200120007060103010005060102030303060500400101000100
      (by decide) ⟨1626, rfl⟩ (by decide +kernel)
  have cert1037 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨149,1,true⟩],3081,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1036 (.nil))
      36 114 0x96c010519012ba902000543012ba8040200000303020900060e010b450103030303060500082901060a01f3040100000500050d01d10401000029c1070005080129c004020400152401061c01000000020328ef0401000a00050e0106060102030600020300800303060b00440101000100
      (by decide) ⟨1540, rfl⟩ (by decide +kernel)
  have cert1038 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨149,1,true⟩],2929,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1037 (.nil))
      34 115 0x2030080040007018901083a010e50010b2c012f9d0417cf020100020317ce0403000002030313000d2401030100051c01062d012ddf0401000500080e0107250102030080020306002cf3020b00050a01f204020000000002032cc70401000003030203060003030303061a00400101000100
      (by decide) ⟨1464, rfl⟩ (by decide +kernel)
  have cert1039 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨149,1,true⟩],2793,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1038 (.nil))
      35 172 0x36890200051f013688041b850500051f011b84040404000a01a50135e50200052f0135e4041af90500052f011af20200062f01030100064a0108600107380133d30200061b01d20419eb0400061b01e9040403000557010033b3020000020333b20419e30d00053c0119d9040400000207000b060103030200080801020306030009220102030200061c01020331890418db020100020318c404030000020300800303061900420101000100
      (by decide) ⟨1396, rfl⟩ (by decide +kernel)
  have cert1040 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨149,1,true⟩],2689,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1039 (.nil))
      31 224 0x862013c83041e8705000529011e810200086201067f01020100082101f50100062101f4041dc30400062101ba010007580107019d013ac7020300051801c6041db10400061801a30100053701070182013a99041d8f0500051f011d8c040300050009620139010006210139c0041ceb0500062101e00100062101030306000303000038c1020000020338c0041ca11400051a011ca00404000003030203060b0005280137c7041be50500062801e304030004000508010301000608018002030600020600051401020336ad041ba302010002031b9604031000390101000100
      (by decide) ⟨1344, rfl⟩ (by decide +kernel)
  have cert1041 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨149,1,true⟩],2553,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1040 (.nil))
      32 194 0x203000046b5060005290146b404239b0500052901239a0404000500053501062d010201000735014391020005350143900421c9050005350121c804040400050187010514010301000c350107210100003ef10400052f013ef0041fbb05000552011fb8020006380103030600030306000708018002030600020300003d9b02000002033d9a044a0b0a1a0924010314010a051f00051a01cd04040000030600071a0102033cb5041ea502010002031e9a04030000020302030617003c0101000100
      (by decide) ⟨1276, rfl⟩ (by decide +kernel)
  have cert1042 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨149,1,true⟩],2417,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1041 (.nil))
      33 196 0x3030203000701b601082f01559902000002035598042adf0c00052c012acc040400050008019301063c01077f0103010007180150e50428b3050005180128b20403000500091e014ffd0427ff0500051e0127fe0403000002030209000b51014c9904268d0500055101268c0200062b01020100052b010303060300053101489b0404160105082908023c0402030c0501000203248d0403000003031d000708018003030600020600051401020346ff0423c3020100020323bf040310003d0101000100
      (by decide) ⟨1208, rfl⟩ (by decide +kernel)
  have cert1043 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨149,1,true⟩],2299,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1042 (.nil))
      31 191 0x8250170d5020005290170d40438ab050005290138aa02000629010301000f430168a9020005430168a80434970500051801349402000c430166e90433b50500052b0133b404030400076c01087401053b01000061a7040005410161a60430d50500061801d3040400040005260100000203608304308709000529013081040300050009310103030200072301005dcd02000002035dcc042ef702010002032ee6040400170006100107080103030600020300800203060b003c0101000100
      (by decide) ⟨1149, rfl⟩ (by decide +kernel)
  have cert1044 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨149,1,true⟩],2145,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1043 (.nil))
      36 225 0x3030200097a01c6d304140f1020120712090914050208010e1200057c0163a90403000001b5890900062b01b588045ac90500052b015ac40200062b010201000f0184010196e102040005290196e0044bb105000557014bb00404000500065f01067c01052c01067401020301878f043902021709120217060211061104020310050100020343c704032000061f01020306007faf0600052b017fae043fe10500052b013fd70200062b0100800303060003070005230102030203060076bb020000020376ba043b9f02010002033b9d0404000002030303062200440101000100
      (by decide) ⟨1072, rfl⟩ (by decide +kernel)
  have cert1045 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩,⟨149,1,true⟩],2013,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1044 (.nil))
      34 163 0x9d6ed02000fe1020309d6eb040100020304ebb61400054101081e01060c010a3701073f010a3301055a01e2ff0401b1c1060005460101b1bf0403000600050e01060601020100071401020100050601060e01030306000203008003030600030d000a1b01e4f10472bd020100020372b8040300000203020306000000020301dcb704050f210f030a070708010f2808010e05010002036e9b04033600410101000100
      (by decide) ⟨1006, rfl⟩ (by decide +kernel)
  have cert1046 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,true⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1031 (.cons cert1021 (.cons cert1013 (.cons cert1007 (.cons cert1006 (.nil))))))
      28 185 0x20310b1d01cc90082020a00050d0104c2d00d970082030305000b0006060105040103050003bcdbe3a2ad05c499d2a7a101ec88c68d8b036dab9d0190c103020089200006040105000203188f088500820a000516010508010301000608018002030604000919010184f10442c1060005180142b80403000002030000000002033ff1041ffb1300051b011ff8040300000303000036e9020000020336e8041bb702010002031bb40404000002030203062600340101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
  have cert1047 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,2,true⟩],549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      32 203 0x8120107cb05cd008206000744010b3e0173d0bf8da1016aa8a301f9e803030e00064a0106d405bb00820600061e0106bb05b700820207000a018401077e01020100052c0154aca7c3fb019ed5d1aca701c3eaa6a0bd035f9aa401f2ae1800062b01020305f105a700820800064c0101e4e1b988d5628598bac920d78893c3035c98b401f1981700092101a5bb889df102b2dec8ded501f9b0a8ff87035983b301eef103020089001d00070601030303030500020305a005960082020305000104008116003b0101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)
  have cert1048 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,2,true⟩],441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1047 (.nil))
      32 285 0x3030200066a01328306d80400082c013baba1a3ef02abcdc09beb63ef95b3f90301aaf5cd0298d91800082c0121b406c3040008019c0125acca93893ea6c1a4cd01ece7b290ef0301a6c4d40296f018000e5e0112c206a80400082c0172bfe084e101c391ce93c54185efb197030196cbc4028ff51800082c010efa0697040008320135c19aabdd01accbd9d4d139c3f39c9b03018fbb9a028cd01800083d010618010bc006810082030700050c010ad605f400820203050002031890fafdb572f3dd89e901a0a58e9083037fa1f10286b2230006200102031ddf8e91f301e586f2d9df02c8dae4fdd50379d7930281fe1a00062101030302d2f885b9ed02ebfaf8a3c102f8bcb1d8ab037697e00280c9030200891f003d0101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)
  have cert1049 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,2,true⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1048 (.nil))
      31 239 0x203030300050c010303050300094c011683d2a0a901c182ec9ced019681c690cf0301b3afc702b99e19000a01840133cdcfb1bb01abb09cc7c701e7a1c392cd0301b2b8e302b6da19000e01890102033ca7088100820303050b0009770178ea8eac830c89c2e4bf60d788e3850301b8dda702ad95170007280109560153fff5fbdf75e88bdcdb0186dc96cd990301b7e6c502a8db180008280102010007280171acebbafb5ad7b1c9b701e2dba0f99d0301bb949e02a4ba1800082e01030302030005060103030500030301a4b68bc6f146bbe0b0d517becae5c70301b99482029eb30302008922003b0101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)
  have cert1050 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,2,true⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1049 (.nil))
      31 223 0x20329dd17f3060008018b012e9717ab008206000506010e7f01a2f9c2aeaf0173b8c302ecc203030e00082201018a93c1e6db018eb5c8c0f72fbcc2eafd037bf69102e8c618000a2e0139ec0fd30082030700063a01b2f5da95a530ac8af0f9529dc4b3b3030183cab302e4da1700083b0102033d9b0dd300820203050b00082f01055201030301cbab81bbff01b590cdd28b3cb099f0d903019cf9bd02d3971b000a29010301000529017c8f8196f501b9d8b9f8e901d8bd96a9e30301a8928d02c9ea030200890000000003030203050002030303052c003a0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)
  have cert1051 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,3,true⟩],503,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      46 141 0x20302030eac06ab0800061a010bd9069a008202030ab206870082020309da0681140006220108dd05f20400090c01f005e60082020600050c01079105d50400082c0106d205cb0400050801c705c80300050801ae05c700820203068b05bf0b00051401f905b9008203030203020305d505b20f00050801cb05af0082020305bb05ae00820d00590101000100
      (by decide) ⟨251, rfl⟩ (by decide +kernel)
  have cert1052 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,3,true⟩],353,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1051 (.nil))
      48 182 0x20304faaa09e40700051b01d5e609c00082020308e68609950d00052c01f0ec08f8008202030487d808dd0d00056101cdcd08cc0082020305e28108b4008202037dbe08971500050901d9ca0889040005140186e507f00400062101099f9707ce008202030303020305f2d807a10082020309a3eb07991b00060a016cb406fc0082030302033cf906f10082020302031b9006d600820203178606ca00820203149006c40082020311f106b9008232005d0101000100
      (by decide) ⟨176, rfl⟩ (by decide +kernel)
  have cert1053 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,3,false⟩],219,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1052 (.nil))
      41 293 0x20314e6f1d89f01e186ffb9ab03ffa188a0a502c79786a9f104e5b18f90eb0501f5ce14fb0999030200892b000601010701ee018202030193e95a9700821cd0fbed931daae9b0ff248b978bb109e3cde5d510c3fbc0870520f3ce598603020089079fe7ee8d1495e0e8a102b5a2cfaf06dccaf88b1ce4b1b9d9051faaa158d603020089020303b08522ea0082030303fb9a1c5f0005510104c1c818e70500051b01808315f0040005090191db15880400051201cc8913830082020305ee8411f40082030305ffb311b40082020306caa00fad1f000509019ead0da90400051201b3e20cee0082030307bbd30cd30082020307ccae0ca01600050901abf70b8b0082020303f4c90ad70d00050901b8c10a8c0082020308bcb009fe00820f004f0101000100
      (by decide) ⟨109, rfl⟩ (by decide +kernel)
  have cert1055 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,4,true⟩],45,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      14 621 0x1a5f8b6a902c692f5a501aea9f9db02c8f8e18b01e3ddb9af01b18fe5c14bf4bde519a6e9f7081ea903de012c000501ad0128c1868fcbcf26b8a6f784f31df2f3ceaebd12c184c2e5f50ce88cfd81d109fbd19a8fbf04a2d9d4ab9b01b69df1b989080b91a919d006bd38000601e0011af096d3a50bc2aea3d926db96e4b703ebba8bf31f84a2ccd105048baea201afdc0302008916d0d6e9eb16b9d0a7f707c5c7cdf916ae8d86fd07ba84acff0503c6dcd401a6c60302008925a0aedddd29bbfcc1f10cb5ba9f9f2bc9e3b3fb0ec3a191a9050390b6ed01a3e50302008913a1c5b7a321e1869f8f15a689b6e12980e6d3851cc5e9ead70502d883ed019ca40302008905cdb7bd8f28d486e5ab01ef92bf850dc6d7ccb913b2ba93930502bbe0bc0197e9030200892789ecefe123eff8ba852ae3de98cb0bfad2e8d712eeb8c79d05029be3d50195dd01da0006018a011402ac010303030304000303040002bbdffdaa9fad04b8f68cf89d8104e38f8fc59ccf05b7c194df9beb05e1da97ac9bb9050bdd02bd01b70302008946a2caa6cfbf0888e08abaab3192cde9a8ed34bca0d9ca9536918a91dae910b0efa38dcf1285d8db9ea339badd81fc910805b484138405c87000064c010db4e584c915d88196cd29d4ea878319e9cf9fcf2de6b890850502befe91019298030200890386d5d097119fd6809313cec0ddbd18ac9698911adb80f5bb05029287b4018bbf46000c580101d490c9e902b4debd9301ddf6d1a90304ac9b11c805b90303008972f2b0edd1319ede8ab50199cbf0d3bb04bf8394f310b4f4d8e76cec95ddf978e287a1ed28a0d7e0cf08028989a2018997030200895000130101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have cert1056 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,4,true⟩,⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      23 686 0x46bcf59b01849bd497018ec0e481259b91c101a38b83d52fc0a1ab01adb093bf39e5b195086ea0068a02a32b000601d20100004d8cc1f4835dcea4b3af60aeca93a11daf9dd19965ef95d385208fc3b18b68cfbbb2f722efe990fd08099b94de01e196030200891ad6c2fa814880a4ece54fc79feacb59d0c3e7d35ed595e6976197bee5b9669c90e3fd68deb9e39f080884d0dd01dbf00302008969cc91dc855ad7a991e946c3f5aaa72bd4daf5cf1e9d8ddba317c1a78e8d0a89d9f3e103adf3a6cb0806c2c6a901d2a703020089248dbfcea34c85c7fecf2faf84d0b12cbbc4f3d96081cc96e50fe581c5bb43ab88e8c75d8e8cba8d080cc5ca1b9a030200890303050043f9bacac11d8fbdd6e539fdd8a4bb19e69cf4e309dabf9cf736d4b7c2b926c8d9eacd53c2d2908f0804c1cfd301bbda0302008962dea2f0a766f1a9b1e3449fa5dbdd5cdcaaaaf568faecd2c13a8aa6d4ef46a8e8fcbb17b8a2fee90803fcd3c101b8cd030200894a89bc98b93e83f9a6dd5fadc89fb321e5b8c88b388197edef438f87c0e159aae6e6c564b8d6b9b70803b581b801b092030200895ae6cdd29d3687acbac11ea299f0df459b8ad0a758d7c3808b2db5f886c540f2b0b6a915d0e5bce30803918bec01ab8e030200890fdba5d7d361cbaed5df4bf3c0df912efeae96a920c3e4f1f519a6c09fdb0aebf6fba703ced2a98d0802e8bcef01a8e00302008961dac4dac529eff8eff920c8ec9e9737bfa0928f0dfad2fad32e9893c0ad04d3c6a8f124f186eecb0802bd85dd01a29b030200892cbc919cc95ee2d1c9dd3293f595931a809485ab42f68aceef57b185f3d116a7ae9aa52ae2a9bf87080299b5fe019ea10302008918e695818365bddeb0cf4ef790c2a10dc3e3f8e921e9f4e5c560fce4adab0ba3a6f7974ab696befd0801f0e6f70198ea0302008904f4002b0101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have cert1057 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,4,true⟩,⟨31,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      31 893 0x1beaaff9951c9a49d01b6bae7ab4ef99ca31b98b6df01b3eadfb1018089f9ed0298dca2bf0801bbba07f7022c000501e30101e6999b88d706fa85fdb0c30380bfb5a2c502a8d7a9e5c105cab5e6b6bb052db3922c9708c62600080696011a9aaac6c726bec88aed0cea9883cf030affb1c301f6800303008955d2eea6cb4afaf9dbd71cc6a4e2991a96a7a6f118fea8c99d45838087b343eb81a9df16ceab8df50809cbdc9c01f09b0302008939bbeac7b73ef18ab2f330f4b2e0bd3c83f7e5f514fb83bbd12e87a093bf06feabe99b208ac8c1890807e489ce01e5e17f000502bc01b6d7cba12be5ac88c518929d998b1bd998cd934a8dad9497088689ddd936ba9ea4dd4dd4a8c89f080efcab1ddc03020089030305000f97d6ccad40c8e6808f33a3b19e850305b1b5e301cd89030300894c92cbadcb3791a8ad993090f282b30304df8cfc01c9d70303008946fa99bdf351b592e09f17d3b394d10691fcebe956d2cfb1b525d1cafa9b1cf0efe5e745919988cd080489cc8501c0b8030200893590b39c9f16e2bac2fb2fbba0a7b514f0def1ad07cbbe96a92dc9c4d5e720a4a3fae346a2aabaa10803dedccb01baf801cf000502d301aab4d9d11b84d3fcb546cf85af9b459bfe8ca344c2babae717c581e58916ebbe93cd438fb397ef0803ae9fae01b8ae0302008905f8d1ab9728e6c8ddd301fdc5e3dd09dd8afd950dccedc9f13c95b5dd9f408598a9fb15acb2e3a90802fab4a101b19c0302008948aacac5e305bfc9dfcf53cf8cd3a109a18ab9b93dabb786c557b0cdad8b3299cca0974c9ee2c6dd0802cff1fd01acf30302008922a1a7e8a92897e7a1ed29969cc0e32abee3bfab2b9386fecf2bbd98dea12c91bc9dc52cbbcdfd9708039dad11d9030200890ea6c5d0c10690c2b4e50285c0e6f703029fb4d501a6fc01e4000601d2011dd7dee6b94cbdb6febd09f2caa2932890cbc9db379fcc9dbf3ee78cc7b14df68d9b9555bdcdc5870801fda1de019ff70302008934afc7caa549b9ddaed911bac2c3b702a792c5df53fee8a0f323c9a5b4bd1bffcdb5d144ebb8a39b0801eec1a9019cde030200892193f9e1ff1afb83eddb0b86d3a0d513cbf782cd44bf9fe0c903d7c6b5c734caef93c34d84c3c2c10801e191b3019b9a030200893fcef3c08b01e1b6dd9750db9aa6d9259ba89db13c8c8685dd1af3de8cf331e4bbf59f10cc93fcb50801d4df8f0198a30302008901d0003b0101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have cert1058 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,4,true⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      33 709 0x2bf2edfafcb3bf48a1d1fde8838361e3b09adbf3c530d3a2a4eed1ed188b9ba9f881814a9580c1e2c2af31ccf9c6ebf1c363d6deded6b2f10805cb01c279030200890187dd8efdd4fb54b0eec9c2a72d9f84ff9ca90196ba8af4a1cd6fa8a1a9fbcf0501a287089802f46a000604cb010303000000000203028dd901feab00821ba6d192f90fd7e1b1ed12b382bd8317e9c4d3af1ac4e5dec5050aa0b28401f8ad0302008915b5b5d8fd0d94fa998119de8bb5df16fdf7cb8b07d4d2c3d90508a8e2c601edc75600052501cff89ca710f7efadf303effdb48d05d2cfe4d114bd948efb0506d09ab801dfda030200890bee95e7990988da9f8d03fa87a2b315cf97cd8f10c0c4d0b50505e0fbd801d48345000502a001b9a993d9148a879ed3020588fc9a01d0c2030300890cf8d1b0a119bca589f504a89b908b11e4f3e4d718c3a08efd0504adc8bb01c6fb03020089108086e3b317f6fbe3f10203ffdec701c1a34c000502af01e3fafcfb03c180cfe708f6d3d4a913e1f9ddad1997cce1ef0503cbf5b101bece030200890cced6f49b049a9cfc89020394c0d801b79d03030089189cfeb7a102b4efe8e51ad5f8ffeb13b39ee5d70fe1f1d8cd0502e7878b01b2e10302008905d5cde48b0ab38ca2f714be93b9b90ce1ebc2ad16ecf2d8ef0502b39de801acd00302008909e6d9c7b31093f4c0af03a29ded9105b1a6eae514b286bbd705028eddb801a5ae0302008906f6ed878706fa91f5f302a7cf82ad14f4ffbfb110a2bccbeb0501fefae501a28601ca00054a018afec2e505de99b4890ad4bca2a714c181fee319b7a4ed810501f0d4e701a0bc0302008918c3c5e0f916bbd9ddcd0896c1f5d307bec8c9ef158be786850501e3b590019db803020089048392fcc913f7ffeca30201d7abc1019bfe030300891ab7ccea9313a69e939f128e8184e10fddc6e7e50ec5a9d9a70501b8e8ef01999a030200890184003f0101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have cert1059 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,4,true⟩,⟨23,1,true⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      40 807 0x8819a939f1097c8cbfb02d5de86b514a2dfe8a906e0f5a2e30503fe83d301cddf210005029401c5e6fea9039df5a3ed02c1f7d4e30189fcb6cf2dfee7c50505ba96161c000502970103030500139fd686bf15a5b9d195020383b0dc01c1ec0303008913d1b6ddf10ee5a3eed506c5e7c9fb0caf9ab787048fde92ad0502d5adbc01b9d63b000503e001f6adb9f908f58dccfd10ed81b7d30ab4bdd6bf12acb1c1950501eab7128d030200893ee9dcc0bd05a5a0abbdd101e1e08ebf9b0301b8fdbb01b5fb3b000804d40112bf81eb870b8ebdecc3069580cead12cab1c8c10dd0f4aaab0502afb8eb01b49803020089049faf94f30898fc869f08ed9e99910a95e2bef50aea84d1e705029edee801b0e5030200890fd0f087b509f1c8c1e9059afad7e712968abaa30dbfbcd0a105028fc1ff01af940302008907b09dd5e109c4e2a28502badf9ccb0acf84c89703c581c2dd0501e9849d01ac84019000050398018fefe5d90ce88989b30201c981d801a2a3030300890e99bdae9b168394dfa70c95f8a1c90ee3eadccd04f6ce9eef0501baabce019fe30302008911d586b281119195ace505f1d7bbab05db878ef710e3f4d3fd0501a48a0dac03020089020305000d909aa2d513a0a5dac70201a1bcbd019b8e03030089030303f7a29b8f8d06d5a1bfe4e10884a1928fcb030194d1fa0195e80193000602a4011597dcc3d702da88fb9315f891909d0fe3cacdb10cd9a7abfb05018d88bd0194e80302008913c2f790c50bc782b3b915b199ff9712dd9de093069f89f5b1050182d7950191f90302008912d5b681bb11c897bcc7069cbcd5e905edb2beed10ea838ecf057aedc5018f9e0302008905a18f9dc70f80d699c310d0ccd8ed13f0b9d7c115c0b096eb0573e0c6018dc1030200890bd3e8b9f514f7cbe4a912e1bfe2a70eb5a7dea30c9f9bdca1056bffa1018b84030200890df0f4e2eb0991cac4b713c0c3eff911f68b90bd05fcd985bf05679ca40188d703020089089791d9ed06d8e99c810a9594b08f118dead8ab14ca95ecb90560de990187f603020089109586abaf06f6de92cb14a1f4b2e502a7ca86990fd2e0a6b3055adca80184a90302008902a2004d0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
  have cert1060 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,4,true⟩,⟨19,1,true⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      46 1242 0x18fbcdc3e702ddb6a5832dc1e29c8d1c96b6dac513c0e0f9e10f95f689af06c0a0a8cb0295b5b8990830e9a377cd0302008908a7dab7f933b0ccfabd27fb91989318dec1bfdb119099d3bf0da985ddb105daddf19501f3c9fb87082d80de75c560000532018d88e9af23f9fbb9eb1bfba790c536c0a9defd0bfdfebdf92ec1d5b5d703ffaa94d326c3818cb1082ab3a872ea030200891c8cdcfacb2bf5f894d71bfb98c0f919a3e7e9b133eac5e1dd09a98895d323efe68dff3193958a950829cba3725e000502c50114a0dde7a520cbc4b8f906e09fa2b72ed7d3e4df0aeec1bdd314ecaece9d28e888efb132e5f5fffb0828e6c271dd2e000506eb01c1d9c58119ebf9bcc526d990f1eb12d292b3b308ced394971fbfa9e8d915bbeac9bd2cacc19dff0826cac271800302008931ea9092d7359dfbe893239aa9c8fd30ae84a4f536f7f1d2f11eaab285df24f49fb3db0ca6dfe6c90824a5b76ecb5f0005029301f1cb908b32beb6e09923b6b6b8930322cf9d6dcd0303008926d899bee728bede83831fbf8282ad268bd699c50dbfca81811d8bfa98ef04bfee80ab148c9e98990821b6ef6c4500050390010aaada94c1349fcceba5168597c9cb25c6e7e4f311b599ceb707acb2c3992affd0f4fd20f6e9e9df0820ee916bd92e00056401f5af89bd33e886a5b109a78fd8bf1b81d7d2a723eefbcf9b28a5cdcdd53192f1cac935c9c3c983081ff8fd6b8b2d000502de0184e7f8bb019c8dc3c70daca2d2e91dc1e9bcc125ccccf1ad29d1fecbe331dce280cf35e293db85081edcff6a98030200891ba7b6c4d31bd2a48dbf098d9296f115c9c2d3c91be7daf1f50384b0dcfb09a2c8fba728a48baecd081dc9b069835f000502de01ddced8a91183c6a5ed1febbeb5c333cbb3f58b05d6c28ccf0acebfbcc114beba9ca519b6b7cc97081cd1c268960302008917e5ce86a72a89dfbea307f79a828d24e4f8e7c5339be89aa102d2b3abaf1189a2de8b18a4dab7b9081bf1e867ad0302008924c194f5a31fcb83b4cf31aea4d7a136bbd7c2d91d8ffad4a510ba8c9d8b2ef39bf6f7229dadbfdd081b968666e701910005039001f099c1f907ca90bebd37bdfbc6931ab0aad7fb27dbf8c4ff12bfa997b11feaf784b50acea7d6e7081a9bb266810302008913cfe7a8b108b4bec8951991c6d09b0a9fdeaae302e6ea98871afce6b2e913c3f2a08d2bd9eebaef0819b6fe64fd0302008928b7d9c58d19a6a3ccc10dbd9decaf22f4b3f1d72dcffef4ab178bae91c521e6f994990ba2a8b1b30818d7bd64bd0302008901b9eebde518c482b9b9138a9eacd71eb492b3df0896d6939318faaea6fd02dcf286b113c0ca9a9b0817cfe063be0302008927aec8d0df08f3a1f3db32a88ba0b51f92dca6ad15c884e9a910e2d98ae7079881cde302b2d5efa10816f9c862a5030200892d91f3e8990bb08febbd21d2a0909307c5c9a3bb16b1d4919f1de7d9c8912cd3e4b5f53489e9ece70816a7e3628703020089339b8be09335e9e7d2bf118983f5b12ab98fd9c9379195cbd505d8abfcbb12b0b1eec718dcb4e7cd0815d8d160f50302008904aaef81cd21dea4bca126d1c2dbaf07fda2d4d730b7ff99cb0cf0c0f3e535ab9db8d911e3df92f30815a68460d803020089369bf1d68b179e9eb79737a1eea2992a9796e8d107dfb4e7dd12b5fa8bb327e384d2df32b9c9f6b50814e8bf60830302008903c100590101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
  have cert1061 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,4,true⟩,⟨19,1,true⟩],149,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1060 (.nil))
      45 1137 0x30301abdf01a4e90082020303d79871bc00821fedadd7a115cfc7d4a50acf8f9d8b0ec5bdc0f32cb38af6f703c58589d921b2d2bfdd30a9b99adf08019e98d601a0ca0302008929fcfba6ff19fae8f6bb0dfefeb7d5239d8e948d2dec9682a917a1a3d5a721f0abc3c30ba5b996c1080194dc97019dcc030200891fcf809adb35b384bf872fddc8b98902fddad6a124b2d0ad8d358d8b98c31edd94a78f2fb7cf92c508018c8fe9019bd9030200890b968699f104e4f0afd528f59fe3bb33f2c1a38301cca5bac7209e848ec925dcd4eead0cc9c6fa8f080182ddb50198fc0302008917a1eae2af31e8e982ab07e0cea0e507bac1e6fd2399f1ee99159793cdd730f6c3d4f322f3e5b4b1087cf9e90196b1030200891081c28ecf2ac3deb5850e96ca91d703758cfc0195c60303008917f7e7eaa51ac9c6e6971bba918fbd036de9820191cb02c600051a018182c9fb0d80abc3a904aae3ebe3036abcf10190ea0303008927a1cf80b928de99c3dd1fd7bec2f3269ae9af9b0dca88c19f1d948eaeb104c3adc0b5148db3adc70867a1fb018fad030200891ae88e9d9b1bb792eaa708f884df892888dec3811bded590ed15c9d0b7e3099fc785cf038ac2acc50860b4f8018ed07b00056601d2e99acf0bcbf9818b21e7f1f6a507d2fbf4fd16baf798b91deef4ea972cd6f08dd3348aeddfb1085684e2018ac10302008916f6d389a321de88feaf1a9ebff0c1109f8988d90b9fadd4e508dfbffaeb03dfe4c6f7019ff6ecfd084ffcc50186de030200892db0bde6ff33a9eae7db34a8dcfd9510b9ace9cd36a6c1a88911b89eff8737a5b3bdc312b79194c1084df0aa0185c503020089119af5f2992f9cdbbffd18aacbbe930cb484febb22ab9882df2da6e1c4f10bb98880f516b4d1c387084befd10184fa0302008908a5e5ebd503c78789c927fabfd4870e8dfaacaf0197d7d8c332c1b2f6ed25cb90a3811f8ffef98b0848d9a50183e80302008923b2ef98d30799d7809f30feedb8b11ea9facdc914ffc1989510aaa4bdbb06ffeb888702aaceadad0846a4b30182920302008904a8bbf5ad11e581ebc126d0dcaccf0ad0e8bb9718c3a4e6cb1fbcc2fca52daeffa7d934a89dbdb30842f6a50181cd03020089020316b405d700820303050037daffeb9d37e0d0a0b137e1c8a99f37e2e8b58737e3b8bafb37e3e0bdf537e4b0c3e937e4d8c6e3083bf2bb7dc00302008928eecf84bb31b296e287209be999c909a8d78ea135d3fad0ed2ff7968e8324bdcd88af1ee0e8c5c508399cbb7c88030200890db489b7d12dcc88b99529d4cbc2db11e980e28321e5d1d5e70df1c3ebc91dee94dfad09fa86f58f0837c49f7ad6030200891c90cdf193048affcadf1bfcbe939116d0c998e913facedbd52ec287e19b2bec8da4870eced9e1ad0835f6f97a9c030200892194b7dfe92e8bc3d2ad0b86e7f5a3149084ec8b34c789cbcf28f095d7a111c2adeec505ebb9fa97083481a578f2030200890c8591fba534fd9bce9916cdffc19725f3f1a2df11d4b3efb307c4d595dd2b8a84aad120faa5d0fb0832f493788303020089059c00570101000100
      (by decide) ⟨74, rfl⟩ (by decide +kernel)
  have cert1062 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,4,true⟩],19,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1058 (.cons cert1057 (.cons cert1056 (.cons cert1055 (.cons cert1059 (.cons cert1061 (.nil)))))))
      27 951 0x1979f8e9a81f540e8e1c280e96780e38a8ee730ded392858f15cdcb9680a356f6d4da938d3be5ccde8ea17d8ed6a2a18b0816a006d704b8380005069c01c09acca1019df5c3ff930203a6e41d910bec030314000a01d20112b6c6d0d6e3f72bbce181f9d3eb069297c5c7cbfd27b0d1a8f4cbed1f8c8ca4cffbf1028687ecc2c3ff2bc986d49493eb0ec3829c86dbf90805ae01ee01a503020089378bb7c3a2810ab4bbe9b9a54ffb958699ab22a2bff0afb70bb695a5babd057bb408f903d5030200896c00056c0103000000000ef4b5b98d04fc91e8af0205bf82a901dfb50303008902036bf30c8d008203030500020301868d09a500820ccedfd1e289098bebcbbccd08c0d89fe18307aab1c8a9ef06df9e9ccea50554d78001d684550016059b0103ddab92f29f94ff018690af9ba4f2a302c3be80adfe91ad01f79bcde1e2fbb501d18ab4bbd5b0b903b4c99ef4bc9abf038eb885ceaecfc30184e881efba9ac10801dc654c03020089198bf788dbb71aeca7d0d4cb21b2dd88e58d04cabef5bbed08f9b7f09c990b90f4adccaf0fbfeda8acdb11d7a9e5dcf10816d28420cf078c03020089030304000303040002b5c19df501b7d3cbc16795dfa772efe1a702ab9fbddb22b1f58d01dae1d1c102b6f9bfdb0831db04c401fb030200890cb6dcc2a5af01b2eceeacfb08dcf8e195ad09d182e5cbb9039b80f799930510d9cd1de006f001e3000603a20149aca2df9b30fbe7ef8741ae85eea905b2b9a5c16292c1eced15e4d7a4e372c4dfec8f2696f5a4850805ce8cf101c38b030200894ef7f69d8144f2e4cfe5439cccadcb40ff81aad33ff09be9973fa8e988b93e9a83c6fd3dd2d0e69f0804bc85f601b7db030200894d939b9daf4490e2998b42d0ae838540cfe8bafd3fcfc5d6f93f8fb4a4f73e8f91c0f33dcf808ef10803f1838601ae8f0302008978f2e9f39933e888e89d28a6a3a6b36ae2bb96bb11a2d8a2df5fa0d5d4d105e0f2e0f553def092e70803b5d6df01ab9f030200896c9ec5f6c71cedb2daa34cfee6f68d12b89384e532c3e0c28142c9c7a0cf62d594ddeb72dafbbcb90802f8849b01a3b20302008970c1cd94831ed7ecd4cf77a9e3cec120fac9bdb93391f3eae579ccc0b7ab1185fbf8f757c0c8c5bd0802d99092019edd0302008977c2a1a6ed67e9999aa150e085b0ef5af38ff2f722cdddde8b43e9fc89c50bc4c9f4d92ce0e8a0930802b696ce019cc40302008901d89de39b12a0f8838752b1a993c92d93fbe8c157f49cc8ed6da4acf9831da6deedcf32d6ef9de5080290e7950196bc0302008903a000330101000100
      (by decide) ⟨9, rfl⟩ (by decide +kernel)
  have cert1063 : (⟨[⟨3,4,true⟩,⟨7,3,true⟩,⟨13,2,false⟩],17,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert1054 (.cons cert1046 (.cons cert1045 (.cons cert1053 (.cons cert1050 (.cons cert1062 (.nil)))))))
      20 363 0x2b00008533f9babeea9716a1e29af6d307b5f688fcf1032eb302f10189511e0006220104ce97b89cab03e8c6d7c0f905eabffc84d30304db9c0ab402c3019a1c000701a601e2ee91fbb7029ee2dcedc30293b69480c50284a5b2ef9d01fcdd82a6c901f8f8ea829f01f1b0b9b9cb01edcca195a1083da1f125c405f702a503023b00051201069cb8bf0187ac0dfa04ad0b00081f010403040300086901089bc6cbae0ddfbd4d950fdb030300891000066901040003030ea59f01b0b8008202031ac2e95db700824fd1a9ebfb66fcbda69722a9bf8cdd0320a483038cc403020089000002032ba3c137e10082020303030500030303033f8298258200824b001c7d0103036ec7e005b7b70082030301b48ad1020003020301b48acf1900051e015a85a804030000030302030600218ca3020001950203218ca1190005200110c6910403000002030080030306000cd29f02000fdb02030cd29d040100020306a98f04032500250101000100
      (by decide) ⟨8, rfl⟩ (by decide +kernel)
  exact box_closedBelow_iff_raw.mp cert1063
