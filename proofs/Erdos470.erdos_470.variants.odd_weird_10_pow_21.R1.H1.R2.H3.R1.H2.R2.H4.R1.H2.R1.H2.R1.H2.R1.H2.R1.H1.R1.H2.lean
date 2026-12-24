import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
alias Qa:=Option.bind_eq_some_iff
alias Qb:=Nat.mul_le_mul_left
alias Qc:=Nat.mul_le_mul_right
alias Qd:=Nat.sub_add_cancel
alias Qe:=Nat.add_le_add_right
alias Qf:=Nat.mul_lt_mul_of_pos_left
alias Qg:=dvd_mul_right
alias Qh:=mul_le_mul_of_nonneg_left
alias Qi:=Nat.mul_le_mul
alias Qj:=Nat.le_of_dvd
alias Qk:=List.mem_cons_of_mem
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
section
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
def H1 : Prop :=
  let closes := λ (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) ↦
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (λ s x ↦
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (λ x rest cutoff ↦
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (λ _ : ℕ ↦ True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (λ x y ↦ x.1 < y.1)) →
      let n := ((xs ++ ys).map λ (p, e) ↦ p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,3,true),(7,3,true),(13,2,true)] 31 4 (10^21)
def H2 : Prop :=
  let closes := λ (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) ↦
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (λ s x ↦
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (λ x rest cutoff ↦
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (λ _ : ℕ ↦ True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (λ x y ↦ x.1 < y.1)) →
      let n := ((xs ++ ys).map λ (p, e) ↦ p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,3,true),(7,3,true),(13,2,true)] 31 4 (10^21) →
    closes [(3,3,true),(7,3,true),(13,2,true),(19,1,false)] 21 3 (10^21) →
    closes [(3,3,true),(7,3,true),(13,1,false)] 17 4 (10^21)
theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 bf
  exact h2 h1 bf
end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
end
section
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
      have fu := (e2 z (Qk _ hz)).2.1
      obtain ⟨a, ha⟩ := a0
      obtain ⟨b, hb⟩ := fu
      change q < z.1 at b1
      omega
    · intro z hz
      exact e2 z (Qk _ hz)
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
      (ih (λ y hy ↦ h y (Qk _ hy)))
theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, b1⟩ := hs
    obtain ⟨g4, a3⟩ := Q0.mp b1
    have f0 : ∀ y ∈ xs, Nat.Prime y.1 := λ y hy ↦ hp y (Qk _ hy)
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
      exact ⟨y, Qk _ hy, md⟩
theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (h9 : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs a8 ht ih =>
    obtain ⟨hp, o8⟩ := h9
    obtain ⟨g4, a3⟩ := Q0.mp o8
    obtain ⟨ma, kz⟩ := ih ⟨λ y hy ↦ hp y (Qk _ hy), a3⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, a8.2.1] using a8.1, ma⟩
    · simp only [List.map_cons, Q0]
      refine ⟨?_, kz⟩
      intro y hy
      obtain ⟨t, ga, rfl⟩ := Q1.mp hy
      obtain ⟨z, fv, fw⟩ := exists_fit_of_mem ht ga
      simpa only [Slot.minimum, a8.2.1, fw.2.1] using g4 z fv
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
  obtain b1 | b2 := lt_or_eq_of_le (Qj hw.1.pos c8)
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
      have n4 : d ∉ ds.toFinset := by simpa using hd
      rw [List.toFinset_cons, QE n4, List.sum_cons, ih b6]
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
  intro xs ys ⟨fc, ht, hr⟩ hp hw b0
  rcases forall₂_slot_split fc hi hf with h | h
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
    exact (Qj h9 c8).trans_lt (by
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
theorem primeCoordinates_three_one_five {n : ℕ} (a0 : Odd n)
    (q0 : n.factorization 3 = 1) (bz : 5 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, 1) :: (5, n.factorization 5) :: xs ∧
      0 < n.factorization 5 ∧ ∀ x ∈ xs, 7 ≤ x.1 := by
  have hn : n ≠ 0 := by
    rcases a0 with ⟨k, hk⟩
    omega
  have h3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, q0]
    decide
  have h5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, bz, hn⟩
  have om : 5 ∈ n.primeFactors.erase 3 := ZS.mpr ⟨by decide, h5⟩
  let tail := (n.primeFactors.erase 3).erase 5
  have a3 (p : ℕ) (hp : p ∈ tail) : 7 ≤ p := by
    have ⟨mv, f0⟩ := ZS.mp hp
    have ⟨s8, el⟩ := ZS.mp f0
    have pf := (Nat.prime_of_mem_primeFactors el).one_lt
    obtain ⟨k, hk⟩ := a0.of_dvd_nat (Nat.dvd_of_mem_primeFactors el)
    omega
  have dg : ∀ p ∈ insert 5 tail, 3 ≤ p := by
    intro p hp
    rcases QH.mp hp with rfl | hp
    · decide
    · exact (by decide : 3 ≤ 7).trans (a3 p hp)
  have df : ∀ p ∈ tail, 5 ≤ p := λ p hp ↦ (by decide : 5 ≤ 7).trans (a3 p hp)
  have er : 3 ∉ insert 5 tail := by
    intro h
    rcases QH.mp h with h | h
    · contradiction
    · have := a3 3 h
      omega
  have my : 5 ∉ tail := by
    intro h
    exact (ZS.mp h).1 rfl
  have kb : n.primeFactors = insert 3 (insert 5 tail) := by
    rw [show insert 5 tail = n.primeFactors.erase 3 from Finset.insert_erase om,
      Finset.insert_erase h3]
  refine ⟨tail.sort.map (λ p ↦ (p, n.factorization p)), ?_,
    Nat.Prime.factorization_pos_of_dvd (by decide) hn bz, ?_⟩
  · rw [primeCoordinates, kb, Finset.sort_insert (· ≤ ·) dg er,
      Finset.sort_insert (· ≤ ·) df my]
    simp [q0]
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Q1.mp hx
    exact a3 p ((Finset.mem_sort (· ≤ ·)).mp hp)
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
  have er : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (λ p ↦ (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) a2 er]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Q1.mp hx
    exact a3 p ((Finset.mem_sort (· ≤ ·)).mp hp)
end OddWeirdSubproblems
namespace OddWeirdSubproblems
def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailMinimum (p + 2) r
theorem tailMinimum_mono {p q : ℕ} (c4 : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r generalizing p q with
  | zero => simp [tailMinimum]
  | succ r ih => exact Qi c4 (ih (by omega))
theorem tailMinimum_le_number {ys : Coordinates} {p : ℕ} (h : TailFits p ys) :
    tailMinimum p ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [tailMinimum, number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨c4, _, a9, _, he, ht⟩ := h
    rw [number_cons]
    simp only [List.length_cons, tailMinimum]
    refine Qi (c4.trans ?_) ?_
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
  have fy : 0 < number xs := number_pos (primeCoordinates_left b5).1
  have hx : number b.minimum ≤ number xs := Qj fy (minimum_dvd hf)
  have s4 := tailMinimum_le_number ht
  rw [hy] at s4
  rw [number_append] at b1
  exact b1.not_ge (hB.trans (Qi hx s4))
theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  λ xs ys hm hv _ hw hp ↦ h xs ys hm hv hw hp
theorem noPrimitiveWeirdBelow_of_roots {B k : ℕ}
    (a7 : B ≤ tailMinimum 3 (k + 1))
    (eb : ∀ r ≤ k, (⟨[], 3, r⟩ : Box).ClosedBelow B)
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
  exact eb ys.length r9 [] ys ⟨.nil, ht, rfl⟩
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
  intro xs ys ⟨fc, ht, hr⟩ hp b1 hw b0
  rcases forall₂_slot_split fc hi hf with h | h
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
    · have gl : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := a0
        obtain ⟨b, hb⟩ := i9
        omega
      exact d0 xs ((q, e) :: ys) ⟨hx, ⟨gl, i6, hq, i9, he, ht⟩, c1⟩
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
      exact Qi c4
        (ih ht (by simpa using c1) (λ y hy ↦ hp y (Qk _ hy)))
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
    have ka : q ≠ 3 := λ b2 ↦ h3 (b2 ▸ hd)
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
theorem pseudoperfectOfDvd {d n : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (hp : d.Pseudoperfect) : n.Pseudoperfect := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨_, s, b4, a5⟩ := hp
  have hk := ZA hn
  let scale : ℕ ↪ ℕ := ⟨(· * k), λ _ _ h ↦ Nat.eq_of_mul_eq_mul_right hk h⟩
  refine ⟨hn, s.map scale, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨oe, kh⟩ := Nat.mem_properDivisors.mp (b4 ha)
    exact Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right oe k, Qw kh hk⟩
  · rw [sum_map]
    change (∑ a ∈ s, a * k) = d * k
    rw [← sum_mul, a5]
theorem primitiveWeirdDivisor {n : ℕ} (hw : n.Weird) :
    ∃ d : ℕ, d ∣ n ∧ d.Weird ∧ ∀ k ∈ d.properDivisors, k.Deficient := by
  have x1 : ∃ d : ℕ, d ∣ n ∧ ¬ d.Deficient :=
    ⟨n, dvd_rfl, λ h ↦ (not_lt_of_gt hw.1) h⟩
  let d := Nat.find x1
  have hd : d ∣ n := (Nat.find_spec x1).1
  have b6 : ¬ d.Deficient := (Nat.find_spec x1).2
  have j9 : 0 < d := Zo hd hw.1.pos
  have bu : ¬ d.Pseudoperfect := λ hp ↦ hw.2 (pseudoperfectOfDvd hw.1.pos hd hp)
  refine ⟨d, hd, ⟨?_, bu⟩, ?_⟩
  · by_contra mx
    exact bu (((Nat.perfect_iff_not_abundant_and_not_deficient j9.ne).2
      ⟨mx, b6⟩).pseudoperfect)
  · intro k hk
    obtain ⟨nd, b1⟩ := Nat.mem_properDivisors.mp hk
    by_contra! gw
    exact (not_le_of_gt b1) (Nat.find_min' x1 ⟨nd.trans hd, gw⟩)
theorem primeDivisorNcard (n : ℕ) :
    {p : ℕ | p ∈ n.divisors ∧ p.Prime}.ncard = n.primeFactors.card := by
  have hs : {p : ℕ | p ∈ n.divisors ∧ p.Prime} = (n.primeFactors : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Nat.mem_primeFactors, Zg]
    tauto
  rw [hs, Set.ncard_coe_finset]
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
theorem noOddWeirdBelowOfPrimitive {B : ℕ}
    (verify : ∀ m < B, Odd m → m.Abundant →
      (∀ d ∈ m.properDivisors, d.Deficient) → m.Pseudoperfect) :
    ∀ n < B, Odd n → ¬ n.Weird := by
  intro n hn ho hw
  obtain ⟨d, hd, o9, b3⟩ := primitiveWeirdDivisor hw
  have b1 := (Qj hw.1.pos hd).trans_lt hn
  exact o9.2 (verify d b1 (ho.of_dvd_nat hd) o9.1 b3)
end OddWeirdSubproblems
namespace OddWeirdSubproblems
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
  have ev (q : ℕ) (hq : q ∈ n.primeFactors) : p ≤ q := by
    have ct := Nat.prime_of_mem_primeFactors hq
    have bn := Nat.dvd_of_mem_primeFactors hq
    have g0 := ct.one_lt
    obtain ⟨i, hi⟩ := ho.of_dvd_nat bn
    unfold p
    split <;> rename_i h
    · omega
    · have t0 : q ≠ 3 := λ he ↦ h (he ▸ bn)
      omega
  obtain ⟨ys, b2⟩ := primeCoordinates_start hm ev
  let a := n.factorization p
  have c1 : ys.length + 1 = n.primeFactors.card := by
    have h := primeCoordinates_length n
    rw [b2, List.length_cons] at h
    exact h
  have o8 := primeCoordinates_pairwise n
  rw [b2, Q0] at o8
  have hx (x : ℕ × ℕ) (hx : x ∈ ys) : x ∈ primeCoordinates n := by
    rw [b2]
    exact Qk _ hx
  have n3 : Odd p := ho.of_dvd_nat hd
  have a3 : TailFits (p + 2) ys := by
    apply tailFits_of_sorted (by omega : 2 < p + 2) _ _ o8.2
    · intro x h
      have hq := o8.1 x h
      obtain ⟨i, hi⟩ := n3
      obtain ⟨j, hj⟩ := primeCoordinates_odd ho (hx x h)
      change p < x.1 at hq
      omega
    · intro x h
      have h' := primeCoordinates_prime_pos (hx x h)
      exact ⟨h'.1, primeCoordinates_odd ho (hx x h), h'.2⟩
  exact ⟨p, a, ys, hp, b2, ⟨a9, rfl,
    a9.factorization_pos_of_dvd ho.pos.ne' hd, by simp⟩, a3, c1⟩
theorem noPrimitiveWeird10Pow21_coprimeThree_of_exponentRoot {n r e : ℕ} {fixed : Bool}
    (root : (⟨[⟨5, e, fixed⟩], 7, r⟩ : Box).ClosedBelow (10 ^ 21))
    (hn : n < 10 ^ 21) (ho : Odd n) (h3 : ¬ 3 ∣ n)
    (hc : n.primeFactors.card = r + 1)
    (b3 : ∀ d ∈ n.properDivisors, d.Deficient)
    (a2 : e ≤ n.factorization 5) (h8 : fixed = true → e = n.factorization 5) :
    ¬ n.Weird := by
  intro hw
  obtain ⟨p, a, ys, hp, b2, a8, ht, c1⟩ := fangRoots_cover hn ho hw.1
  have ib : ys.length = r := by omega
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
  have kc := (mem_primeCoordinates.mp (show (5, a) ∈ primeCoordinates n by rw [b2]; simp)).2
  have il : Slot.Fits ⟨5, e, fixed⟩ (5, a) := by
    rw [kc]
    exact ⟨(by decide : (5 : ℕ).Prime), rfl, a2, h8⟩
  exact root [(5, a)] ys ⟨.cons il .nil, ht, ib⟩ d2
    (g7.symm ▸ hn) (g7.symm ▸ hw) (g7.symm ▸ b3)
theorem noPrimitiveWeird10Pow21_coprimeThree_of_root {n r : ℕ}
    (root : (⟨[⟨5, 1, false⟩], 7, r⟩ : Box).ClosedBelow (10 ^ 21))
    (hn : n < 10 ^ 21) (ho : Odd n) (h3 : ¬ 3 ∣ n)
    (hc : n.primeFactors.card = r + 1)
    (b3 : ∀ d ∈ n.properDivisors, d.Deficient) : ¬ n.Weird := by
  intro hw
  have jb := (smallOddAbundant_has_three_or_five hn ho hw.1).resolve_left h3
  have a2 := (by decide : (5 : ℕ).Prime).factorization_pos_of_dvd ho.pos.ne' jb
  exact noPrimitiveWeird10Pow21_coprimeThree_of_exponentRoot root hn ho h3 hc b3 a2
    (by simp) hw
theorem noOddWeird10Pow21_of_support_and_fangRoots
    (h6 : ∀ n : ℕ, Odd n → n.Weird → 6 ≤ n.primeFactors.card)
    (h3 : ∀ r, 5 ≤ r → r ≤ 15 → (⟨[⟨3, 1, false⟩], 5, r⟩ : Box).ClosedBelow (10 ^ 21))
    (h5 : ∀ r, 6 ≤ r → r ≤ 14 → (⟨[⟨5, 1, false⟩], 7, r⟩ : Box).ClosedBelow (10 ^ 21)) :
    ∀ n < 10 ^ 21, Odd n → ¬ n.Weird := by
  intro n hn ho hw
  obtain ⟨d, v5, o9, b3⟩ := primitiveWeirdDivisor hw
  have k0 : d < 10 ^ 21 := (Qj hw.1.pos v5).trans_lt hn
  have n1 : Odd d := ho.of_dvd_nat v5
  obtain ⟨p, a, ys, hp, b2, a8, ht, c1⟩ := fangRoots_cover k0 n1 o9.1
  have d5 := h6 d n1 o9
  have gj : 5 ≤ ys.length := by omega
  have g7 : number ([(p, a)] ++ ys) = d := by
    rw [← b2]
    exact primeCoordinates_prod n1.pos.ne'
  have b5 : PrimeCoordinates ([(p, a)] ++ ys) := by
    rw [← b2]
    exact ⟨λ x hx ↦ (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise d⟩
  have hc : (⟨[⟨p, 1, false⟩], p + 2, ys.length⟩ : Box).ClosedBelow (10 ^ 21) := by
    rcases hp with rfl | rfl
    · have f7 := oddBelow10Pow21_primeFactors_card_le_sixteen k0 n1
      exact h3 ys.length gj (by omega)
    · have bv : ¬ 3 ∣ d := by
        intro h3
        obtain ⟨zs, hz, _⟩ := primeCoordinates_three n1 h3
        rw [hz] at b2
        simp at b2
      have f7 := coprimeThreeOddBelow10Pow21_primeFactors_card_le_fifteen k0 n1 bv
      have a2 := coprimeThree_oddAbundant_primeFactors_card_ge_seven n1 o9.1 bv
      exact h5 ys.length (by omega) (by omega)
  exact hc [(p, a)] ys ⟨.cons a8 .nil, ht, rfl⟩ b5
    (g7.symm ▸ k0) (g7.symm ▸ o9) (g7.symm ▸ b3)
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
theorem squarefreeExcess {m q s : ℕ} (hq : q.Prime) (d4 : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (c0 : s ≤ 2 * m) :
    (∑ d ∈ (m * q).divisors, d) + (2 * m - s) * q = 2 * (m * q) + s := by
  have hc : m.Coprime q := (hq.coprime_iff_not_dvd.mpr d4).symm
  have gk : (∑ d ∈ q.divisors, d) = 1 + q := by
    rw [hq.divisors]
    simp [hq.ne_one.symm]
  have ki := congrArg (· * q) (Qd c0)
  rw [Nat.add_mul, Nat.mul_assoc] at ki
  rw [hc.sum_divisors_mul, hs, gk, Nat.mul_add, Nat.mul_one]
  omega
theorem squarefreePseudoperfectOfSubset {m q s h : ℕ} (hq : q.Prime) (d4 : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (c0 : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) {t : Finset ℕ} (ht : t ⊆ m.divisors)
    (fz : (∑ d ∈ t, d) + (2 * m - s + h) * q = s) :
    (m * q).Pseudoperfect := by
  have hm : 0 < m := Nat.pos_of_ne_zero (λ hm ↦ d4 (hm ▸ dvd_zero q))
  have mz : 0 < m * q := Qm hm hq.pos
  have ia : m < m * q := by simpa using Qf hq.one_lt hm
  have b2 := squarefreeExcess hq d4 hs c0
  rw [Nat.add_mul] at fz
  have b7    : t ⊆ (m * q).properDivisors := by
    intro d hd
    have c8 := (Zg.mp (ht hd)).1
    exact Nat.mem_properDivisors.mpr
      ⟨c8.trans   (Qg m q),
        (Qj hm c8).trans_lt ia⟩
  suffices x1 : ∃ u ⊆ (m * q).properDivisors, ∑ d ∈ u, d = (∑ d ∈ t, d) + h * q by
    obtain ⟨u, hu, dt⟩ := x1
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
theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (d4 : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (c0 : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (a4 : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (a2 : a + (2 * m - s + h) * q ≤ s)
    (f7 : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, a5⟩ := a4 (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq d4 hs c0 hh ht (by omega)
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
theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (a4 : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (n9 : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x d5 ii
  obtain ⟨t, ht, hs⟩ := a4 ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have p9 := QL (f := λ d : ℕ ↦ d) ht
  omega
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
  have gm : q.Coprime m := by
    rw [← hm]
    apply QD.mpr
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Q1.mp hw
    have bh := (Qv.mp i3.2).2.2 y hy (q, 1) (by simp)
    rw [← pow_one q]
    exact Zl _ _ hq (i3.1 y (QC _ hy)) (Ne.symm bh.ne)
  have a5 : ∑ d ∈ m.divisors, d = s := by
    rw [← hm, ← divisorSum_eq (primeCoordinates_left i3), hs]
  have e5 : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp gm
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
  have fk := h (q - lo) (Za.mpr (by omega))
  rw [show lo + (q - lo) = q by omega] at fk
  exact (fk hp.minFac_eq).elim
theorem headRange_squarefree {ss : List Slot} {m s h a b c lo hi : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (c0 : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (a4 : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (d5 : s ≤ b + c + (2 * m - s + h) * lo)
    (ii : a + c + (2 * m - s + h) * (hi - 1) ≤ s) :
    HeadRangeClosed ss 0 lo hi := by
  intro q i6 k4 _ _
  have hu : q ≤ hi - 1 := by omega
  have ha := Qb (2 * m - s + h) hu
  have hb := Qb (2 * m - s + h) i6
  have cc := Qc q (show 2 * m - s ≤ 2 * m - s + h by omega)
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
      have ey : i < xs.length := by simpa using hi
      simp [decrement, ih ey]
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
    (ey : i < ss.length)
    (hz : number (decrement (ss.map Slot.minimum) i) = z)
    (ht : divisorSum (decrement (ss.map Slot.minimum) i) = t)
    (jv : z < number (ss.map Slot.minimum))
    (e8 : (2 * z - t) * (hi - 1) ≤ t) :
    HeadRangeClosed ss r lo hi := by
  intro q _ k4 hq _
  let b : Box := ⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩
  intro xs ys a8 b5 hw b0
  have hv : PrimeCoordinates b.minimum :=
    minimum_valid a8.1 (primeCoordinates_left b5)
  have i3 : b.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [b, Box.minimum, Slot.minimum]
  have iu : 2 * (z * q) ≤ t * (1 + q) := by
    have bo : q ≤ hi - 1 := by omega
    have h₁ := (Qb (2 * z - t) bo).trans e8
    have h₂ := Qc q (show 2 * z ≤ 2 * z - t + t by omega)
    rw [Nat.add_mul] at h₂
    rw [← Nat.mul_assoc, Nat.mul_add] 
    simp only [Nat.mul_one]
    omega
  have v6 : decrement b.minimum i = decrement (ss.map Slot.minimum) i ++ [(q, 1)] := by
    rw [i3, decrement_append_left (by simpa using ey)]
  have v5 : number (decrement b.minimum i) = z * q := by
    rw [v6, number_append, hz]
    simp [number]
  have f9 : divisorSum (decrement b.minimum i) = t * (1 + q) := by
    rw [v6, divisorSum_append, ht]
    simp [divisorSum, powerSum]
  have kf : ¬ (number (decrement b.minimum i)).Deficient := by
    rw [deficient_iff_divisorSum_lt (decrement_coordinates hv i), v5, f9]
    exact iu.not_gt
  have ip : number (decrement b.minimum i) < number b.minimum := by
    rw [v5, show number b.minimum = _ from product_after_head ss q]
    exact Qw jv hq.pos
  have m6 : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact Qp (minimum_dvd a8.1) _
  have c8 := (decrement_dvd b.minimum i).trans m6
  have b1 := ip.trans_le (Qj hw.1.pos m6)
  exact kf (b0 _ (Nat.mem_properDivisors.mpr ⟨c8, b1⟩))
end OddWeirdSubproblems
namespace OddWeirdSubproblems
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
theorem minimum_mul_head_le_of_matches {ss : List Slot} {xs ys : Coordinates} {stop r : ℕ}
    (a1 : (⟨ss, stop, r + 1⟩ : Box).Matches xs ys) (b5 : PrimeCoordinates (xs ++ ys)) :
    number (ss.map Slot.minimum) * stop ≤ number (xs ++ ys) := by
  obtain ⟨a8, ht, c1⟩ := a1
  have e3 : number (ss.map Slot.minimum) ≤ number xs :=
    Qj (number_pos (primeCoordinates_left b5).1) (minimum_dvd a8)
  have a3 := tailMinimum_le_number ht
  change ys.length = r + 1 at c1
  rw [c1, tailMinimum] at a3
  have x6 : stop ≤ number ys :=
    (Qn stop (tailMinimum_pos_of_pos (stop + 2) r (by omega))).trans a3
  rw [number_append]
  exact Qi e3 x6
theorem closeBelow_of_headRange_size_stop {ss : List Slot} {B p stop r : ℕ}
    (ed : HeadRangeClosed ss r p stop)
    (a7 : B ≤ number (ss.map Slot.minimum) * stop) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  apply closeBelow_jump_next (stop := stop)
  · intro xs ys a1 b5 b1 _ _
    exact b1.not_ge (a7.trans (minimum_mul_head_le_of_matches a1 b5))
  · intro q i6 k4 hq a0
    exact closedBelow_of_closed (ed q i6 k4 hq a0) B
end OddWeirdSubproblems
namespace OddWeirdSubproblems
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
namespace OddWeirdSubproblems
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
      have ka : p ≠ q := by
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
  have hx := Qj (number_pos (primeCoordinates_left b5).1) (minimum_dvd hf)
  have s4 := tailPrimeFloor_product_le a0 ht hy.ge
  rw [number_append] at b1
  exact b1.not_ge (hB.trans (Qi hx s4))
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
namespace OddWeirdSubproblems
theorem closeBelow_fix_slot_of_size {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false) (a0 : Odd b.next)
    (hB : B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum *
      (tailPrimeFloor b.next b.remaining).prod)
    (e7 : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B :=
  closeBelow_split_slot hi hf e7 (closeBelow_of_ranked_minimum_ge a0 hB)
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
  have n5 := List.mem_of_find?_eq_some h
  obtain ⟨j, _, k1⟩ := List.mem_filterMap.mp n5
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp k1
  cases he
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at d3
  exact closeBelow_fix_slot_of_size hu d3.1 a0 d3.2 e7
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
def exponentBudget (B : ℕ) (b : Box) : ℕ :=
  (B - 1) / (number b.minimum * (tailPrimeFloor b.next b.remaining).prod)
private def floorSlot (p : ℕ) : Slot := ⟨p, 1, false⟩
def exponentCapSlot (R : ℕ) (s : Slot) : ℕ × ℕ :=
  (s.prime, if s.fixed then s.exponent else s.exponent + Nat.log s.prime R)
def exponentCapSlots (b : Box) : List Slot :=
  b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot
def exponentCapCoordinates (B : ℕ) (b : Box) : Coordinates :=
  (exponentCapSlots b).map (exponentCapSlot (exponentBudget B b))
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
    have jj : (0 : ℚ) < p := by exact_mod_cast hp
    have jy : (p : ℚ) ≤ q := by exact_mod_cast c4
    exact add_le_add ih (one_div_le_one_div_of_le (Qz jj _)
      (pow_le_pow_left₀ jj.le jy _))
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
      obtain ⟨_, _, _, _, he, o7⟩ := ht
      exact .cons ⟨bp q (by simp), d7, he, by simp [floorSlot]⟩
        (ih a3 (by simpa using hl) (λ q' bo ↦ bp q' (Qk _ bo)) o7)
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
      Qi (numericalFit_pow_le hx) ih.2⟩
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
          _ ≤ _ := Qi (QU hx.2.1 _) a3.2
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
  have fq : number (ss.map Slot.minimum) = A := exponentCapSlots_minimum_eq b
  have hA : 0 < A := fq ▸ (numericalFit_minimum_pos_le a8).1
  have jk : B - 1 < A * (R + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hA]
    exact Nat.lt_succ_self _
  have hR : number (xs ++ ys) < number (ss.map Slot.minimum) * (R + 1) := by
    rw [fq]
    omega
  exact numericalFit_cap a8 hR
theorem abundancyIndex_le_exponentCap_of_matches_below {b : Box} {B : ℕ} {xs ys : Coordinates}
    (b9 : 1 < b.next) (a0 : Odd b.next) (a1 : b.Matches xs ys)
    (d2 : PrimeCoordinates (xs ++ ys)) (a7 : number (xs ++ ys) < B) :
    (number (xs ++ ys)).abundancyIndex ≤
      (divisorSum (exponentCapCoordinates B b) : ℚ) / (number (exponentCapCoordinates B b) : ℚ) := by
  have h := indices_le_exponentCap (match_capped_numericalFit b9 a0 a1 a7)
  change _ ≤ ((exponentCapCoordinates B b).map (λ x ↦ index x.1 x.2)).prod at h
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq d2, ← Nat.abundancyIndex] at h
  exact h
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
      · have eu : Nat.log s.prime R = 0 := Nat.log_of_lt (Q4 c9)
        apply Nat.le_antisymm hs.2.2.1
        have jh := hc.2
        simp only [exponentCapSlot, eu, Nat.add_zero, ite_self] at jh
        exact jh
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
    obtain ⟨gv, b6⟩ := Z4.mp e1
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨a2, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih b6 hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih b6 hr
      have e5 : w ∉ t := λ d3 ↦ gv (List.mem_toFinset.mp (ht d3))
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
    (ij : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  have b6 := (QB.mp e1).1
  have hc := cover_of_growIntervalOk e1 (cover_of_bitIntervalOk b6 m4) ij
  intro x a2 f7
  obtain ⟨t, ht, hs⟩ := hc x a2 f7
  exact ⟨t, λ d hd ↦ Nat.mem_properDivisors.mpr (f3 d (List.mem_toFinset.mp (ht hd))), hs⟩
theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (ju : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans ju, hs⟩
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
    (n9 : a ≤ b) (cf : b ≤ ds.sum) :
    Covered n.properDivisors (ds.sum - b) (ds.sum - a) := by
  obtain ⟨b6, b4⟩ := divisorListOk_sound hd
  have hc := cover_mono c9 (cover_of_bitIntervalOk hs hb)
  rw [← sum_toFinset_of_nodup b6] at cf ⊢
  exact cover_mono b4 (subsetSumIntervalReflect hc n9 cf)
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
    have o6 := List.mem_toFinset.mp hx
    rw [h.1.1.2] at o6
    exact List.mem_of_mem_take o6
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
  have ji : q ≤ k := by
    obtain ⟨a, ha⟩ := hq
    change q < 2 * ((k + 1) / 2) + 1 at b1
    omega
  exact (Qb d ji).trans (Nat.mul_div_le _ _)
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
    rcases w8 with he | bu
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
def largestDivisorUpTo (fs : Coordinates) (B : ℕ) : ℕ :=
  largestDivisorSearch fs.reverse B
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
def copyFromBuffer : ℕ → ℕ → Array ℕ → Option (Array ℕ)
  | 0, _, buf => some buf
  | n + 1, distance, buf => do
    if distance = 0 || buf.size < distance then none else
      let byte ← buf[buf.size - distance]?
      copyFromBuffer n distance (buf.push byte)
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
def sortedGrowth (fs : Coordinates) (low seedMax target high : ℕ) : Option (List ℕ) :=
  if target ≤ high then some [] else
    let ds := (sortedDivisors fs).dropWhile (· ≤ seedMax)
    scanGrowth low target 96 high (ds.takeWhile (· < number fs))
end OddWeirdSubproblems
namespace OddWeirdSubproblems
def decodePoint (b : Box) (data : List ℕ) : Option (List ℕ × List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  let i := tag / 8
  let j := tag % 8
  let fs := b.minimum
  let h := if j < 2 then j else ((fs.eraseIdx i)[j - 2]?.map Prod.fst).getD 0
  pure (packedIndexWitness fs i h, rest)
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
    obtain ⟨⟨closed, input⟩, n5, h⟩ := Qa.mp h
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
    · exact prune.sound n5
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
namespace OddWeirdSubproblems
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
    have hx := Qj (number_pos (primeCoordinates_left hv).1) (minimum_dvd hm.1)
    have gx : 0 < number (ss.map Slot.minimum) := by
      have b8 := minimum_valid hm.1 (primeCoordinates_left hv)
      simp only [List.map_append, List.map_cons, List.map_nil] at b8
      exact number_pos (primeCoordinates_left b8).1
    have hu : (B - 1) / number (ss.map Slot.minimum) < q := by
      unfold boundedSweepEnd at e8
      change ¬ q < min (nextThreshold ⟨ss, p, 1⟩)
        (2 * (((B - 1) / number (ss.map Slot.minimum) + 1) / 2) + 1) at e8
      omega
    have a7 := Nat.lt_mul_of_div_lt hu gx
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
structure BoundedBranchPruning (B : ℕ) where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.ClosedBelow B
def BranchPruning.bounded (prune : BranchPruning) (B : ℕ) : BoundedBranchPruning B where
  verify := prune.verify
  sound h := closedBelow_of_closed (prune.sound h) B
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
    generalize fj : normalizeSlots (limited && fast) B b = normalized at h ⊢
    rw [fj] at f2 d9
    clear a2 a0
    rename_i ix iw iy
    clear ix iw iy fj b
    have a2 := f2
    have a0 := d9
    clear f2 d9
    split at h
    · next i s a7 =>
      have u3 : sizeFixedSlot B normalized = some (i, s) := by cases limited <;> cases fast <;> simp_all
      exact sizeFixedSlot_closes u3 a0 (ih a2 a0 h)
    · split at h
      · exact closedBelow_of_closed (close_of_ranked_upper a2 a0 ‹_›) B
      obtain ⟨⟨closed, input⟩, n5, h⟩ := Qa.mp h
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
      · exact prune.sound n5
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
theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (a4 : Covered D C (T - C)) (b6 : ws.Nodup) (d4 : Disjoint D ws.toFinset)
    (d8 : PrefixGapBound G ws) (g9 : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have e1 : (D.toList ++ ws).Nodup := by
    apply QB.mpr
    refine ⟨Finset.nodup_toList _, b6, ?_⟩
    intro d hd d' n4 h
    subst d'
    exact (Q3.mp d4) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr n4)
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
    intro d hd n4
    obtain ⟨e, _, rfl⟩ := p1 n4
    exact m8 ((Qg v e).trans (Nat.mem_properDivisors.mp hd).1)
  have dn : ws.Nodup := b6.map (mul_right_injective₀ hv.ne')
  have a5 : ws.sum = v * U := by
    unfold U
    rw [← f9, sum_toFinset_of_nodup b6]
    simpa only [List.map_id, ws, id_eq] using ZF ds id v
  have hc := cover_of_fresh_prefixGapBound a4 dn d4 (d8.scale v) h7
  rw [a5] at hc
  have e5 : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Zj.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := p1 h
      exact m8 ⟨e, he⟩
  have gy := subsetSumIntervalInsert e5 hc (by omega : C + m ≤ T + v * U - C + 1)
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
  exact cover_mono b4 gy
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
  have o2 {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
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
      exact (o2 hs).trans (Qe hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := o2 hl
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
def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x
instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance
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
    have od := Qj hu ha
    by_cases h : a = u
    · subst a
      have hB : 2 * u - ∑ d ∈ u.divisors, d ≤ G := le_max_right _ _
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hB
      have gd : u.properDivisors.filter (· < u) = u.properDivisors :=
        Finset.filter_true_of_mem λ d hd ↦ (Nat.mem_properDivisors.mp hd).2
      have hs := a5 u
      rw [gd] at hs
      omega
    · have fl : a ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨ha, lt_of_le_of_ne od h⟩
      exact (hg a fl).trans (Nat.add_le_add ((Qr g hq.pos).trans d7) (a5 a))
  · subst b
    have fl : a ∈ u.properDivisors := Nat.mem_properDivisors.mpr
      ⟨ha, (Nat.mul_lt_mul_right hq.pos).mp k0⟩
    rw [Q8 a q]
    have h7 : (u.properDivisors.filter (· < a)).image (q * ·) ⊆
        (u * q).properDivisors.filter (· < q * a) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Z0.mp hx
      obtain ⟨hy, jw⟩ := Zx.mp hy
      obtain ⟨dl, kv⟩ := Nat.mem_properDivisors.mp hy
      refine Zx.mpr ⟨?_, Qf jw hq.pos⟩
      rw [Q8 u q]
      exact Nat.mem_properDivisors.mpr ⟨Zy q dl, Qf kv hq.pos⟩
    have q2 := Qq (f := λ x : ℕ ↦ x) h7
    rw [Finset.sum_image (λ _ _ _ _ h ↦ mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at q2
    exact (Qb q (hg a fl)).trans (by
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
      have hh := hg d (Qk _ hd)
      simpa [List.filter_cons, c9 d hd, Z8] using hh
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
  obtain ⟨x, hx, o6, t, b4, a5⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases dy : S + 1 + G ≤ C
      · obtain ⟨x, hx, o6, hp⟩ := d5 (S + 1) dy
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
theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (a4 : Covered D C (T - C)) (ff : Disjoint D E)
    (g2 : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using a4
  | insert d E b1 ih =>
    have b6 : d ∉ E := λ hd ↦ (ZP d) (b1 d hd)
    have w9 (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (ff.mono_right (ZK _ _)) (λ x hx ↦ by
      have h := g2 x (Finset.mem_insert_of_mem hx)
      rwa [w9 x (b1 x hx).le] at h)
    have hb := g2 d (ZE _ _)
    rw [w9 d le_rfl, Finset.filter_true_of_mem b1] at hb
    have e5 : d ∉ D ∪ E := by
      have nt : d ∉ D := λ hd ↦
        (Q3.mp ff) hd (ZE _ _)
      simp [nt, b6]
    have cc := subsetSumIntervalInsert e5 hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [QE b6, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact cc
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
  have jz : n < n * q := by
    simpa only [mul_one] using Qf hq.one_lt hn
  have ol : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨f3, b1⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨f3.trans (Qg n q), b1.trans jz⟩
  have be : Disjoint D E := Finset.sdiff_disjoint.symm
  have fm : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset ol)
  have ee : q ∣ n := by
    have ml : q ∣ q ^ a := by
      simpa only [pow_one] using Zq q ha
    exact QI ml u
  have hU : u.divisors ⊆ D := by
    have f1 : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have ap : u < n := by
      simpa only [mul_one] using Qf f1 hu
    intro d hd
    have jn := QK hd
    exact Nat.mem_properDivisors.mpr
      ⟨jn.trans (Qg u (q ^ a)), (Qj hu jn).trans_lt ap⟩
  have g2    (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨ke, v5⟩ := ZR.mp hd
    obtain ⟨f3, b1⟩ := Nat.mem_properDivisors.mp ke
    have bn : q ∣ d := by
      by_contra e5
      have i4 := (hq.coprime_iff_not_dvd.mpr e5).symm
      have cb := i4.dvd_of_dvd_mul_right f3
      have k0 : d < n := lt_of_le_of_ne (Qj hn cb)
        (λ b2 ↦ e5 (b2.symm ▸ ee))
      exact v5 (Nat.mem_properDivisors.mpr ⟨cb, k0⟩)
    obtain ⟨w, rfl⟩ := bn
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Ze hq.pos).mp (by simpa only [Q8 n q] using f3),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [Q8 n q] using b1)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have u5     : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Z0.mp hx
      obtain ⟨kw, ku⟩ := Zx.mp hy
      obtain ⟨dl, dk⟩ := Nat.mem_properDivisors.mp kw
      by_cases d3 : q * y ∈ D
      · exact Finset.mem_union_left _ d3
      · have y2 : q * y ∈ (n * q).properDivisors := by
          rw [Q8 n q]
          exact Nat.mem_properDivisors.mpr ⟨Zy q dl, Qf dk hq.pos⟩
        exact Finset.mem_union_right _ (Zx.mpr
          ⟨ZR.mpr ⟨y2, d3⟩, Qf ku hq.pos⟩)
    have oi : Disjoint u.divisors I := by
      apply Q3.mpr
      intro x hx ky
      obtain ⟨y, _, rfl⟩ := Z0.mp ky
      exact j6 ((Qg q y).trans (QK hx))
    have du := Qq (f := λ x : ℕ ↦ x)
      (Z2 (hU.trans Finset.subset_union_left) u5)
    rw [Zh oi, Zh (be.mono_right (Finset.filter_subset _ _))] at du
    have fb := Qb q (d8 w hw)
    rw [Nat.mul_add] at fb
    have ja : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (λ _ _ _ _ h ↦ mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at fb
    rw [← ja] at fb
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at du
    omega
  have hf := cover_of_fresh_finset_steps a4 be g2
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Zh be, fm] at hf
  exact hf
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨c8, k0⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨c8.trans h, k0.trans_le (Qj hm h)⟩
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
    have fg := ih hk (λ p hp mr ↦ f6 p hp (QI mr q))
    let n := u * k
    have hn : 0 < n := Qm hu hk
    have jg : u ∣ n := Qg u k
    have b4 := properDivisorSubsetOfDvd hn jg
    have d8 : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Qq b4))
        fg (d5.mono b4)
    obtain ⟨j6, c2⟩ := f6 q hq (Qg q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have mi : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have ee : q ∣ n := Qp j6 k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' ee
    have dr : v * q ^ n.factorization q = n :=
      (Q8 _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have gf : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd jg q)
    have d1 : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      c2.trans (Qe (Qq gf) 1)
    have t3 := cover_raise_existing_prime (C := C) (G := G) hv hq mi ha
      (by simpa only [dr] using d8) (by simpa only [dr] using fg) d1
    simpa only [dr, n, Nat.mul_assoc, Q8 k q] using t3
end OddWeirdSubproblems
namespace OddWeirdSubproblems
theorem freshPrime_deficiency_lt {u s t r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hs : s ≤ 2 * u)
    (d6 : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u := by
  have j2 : (0 : ℚ) < u := by exact_mod_cast hu
  have s6 : (1 : ℚ) < t := by exact_mod_cast ht
  have x4 : (0 : ℚ) < t := zero_lt_one.trans s6
  have hz : (0 : ℚ) < ((t : ℚ) - 1) / t := div_pos (Zc.mpr s6) x4
  have ec : ((t : ℚ) / ((t : ℚ) - 1)) ^ r =
      ((((t : ℚ) - 1) / t) ^ r)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [ec, ← div_eq_mul_inv, lt_div_iff₀ (Qz hz r)] at d6
  have ft : ((t : ℚ) - 1) / t - 1 = -(1 / (t : ℚ)) := by
    rw [sub_div, div_self x4.ne', sub_sub_cancel_left]
  have ce := one_add_mul_sub_le_pow ((by norm_num : (-1 : ℚ) ≤ 0).trans hz.le) r
  rw [ft, mul_neg, ← sub_eq_add_neg, mul_one_div] at ce
  have e6 := Z9
    ((lt_div_iff₀ j2).mp ((Qh ce (by norm_num : (0 : ℚ) ≤ 2)).trans_lt
      d6)) x4
  have fh : 2 * (1 - (r : ℚ) / t) * (u : ℚ) * (t : ℚ) =
      2 * (u : ℚ) * (t : ℚ) - 2 * (r : ℚ) * (u : ℚ) := by
    calc
      _ = 2 * (u : ℚ) * ((1 - (r : ℚ) / t) * (t : ℚ)) := by ring
      _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ x4.ne']; ring
  rw [fh] at e6
  have hq : (2 * (u : ℚ) - s) * (t : ℚ) < 2 * (r : ℚ) * (u : ℚ) := by
    nlinarith only [e6]
  exact_mod_cast (show (((2 * u - s : ℕ) : ℚ) * (t : ℚ)) < 2 * (r : ℚ) * (u : ℚ) by
    simpa only [QW hs, Nat.cast_mul, Nat.cast_ofNat] using hq)
theorem freshPrimeBudget_of_ratio {u s t P r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (dt : u ≤ s) (hs : s ≤ 2 * u) (hP : 2 * r ≤ P) (m7 : P ≤ t)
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
theorem freshPrimeBudget {u t P r : ℕ} (hu : 0 < u) (c0 : u.Deficient)
    (ht : 1 < t) (hP : 2 * r ≤ P) (m7 : P ≤ t)
    (d6 : 2 < u.abundancyIndex * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have a5 : (∑ d ∈ u.divisors, d) = (∑ d ∈ u.properDivisors, d) + u :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have dt : u ≤ ∑ d ∈ u.divisors, d := by omega
  have hs : (∑ d ∈ u.divisors, d) ≤ 2 * u := by
    unfold Nat.Deficient at c0
    omega
  have h := freshPrimeBudget_of_ratio hu ht dt hs hP m7 d6
  simpa only [a5, Nat.add_sub_cancel_right] using h
theorem abundancyIndex_le_pow_of_fresh_primes {v t r : ℕ} (hv : 0 < v) (ht : 1 < t)
    (j4 : v.primeFactors.card ≤ r) (g0 : ∀ p ∈ v.primeFactors, t ≤ p) :
    v.abundancyIndex ≤ ((t : ℚ) / ((t : ℚ) - 1)) ^ r := by
  let localIndex (p : ℕ) : ℚ :=
    (∑ i ∈ Finset.range (v.factorization p + 1), (p : ℚ) ^ i) /
      (p : ℚ) ^ v.factorization p
  have ew : v.abundancyIndex = ∏ p ∈ v.primeFactors, localIndex p := by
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
  rw [ew]
  refine (Finset.prod_le_prod (g := λ _ ↦ (t : ℚ) / ((t : ℚ) - 1))
    (λ p _ ↦ ?_) (λ p hp ↦ ?_)).trans ?_
  · unfold localIndex
    exact Z7 (Finset.sum_nonneg λ _ _ ↦ Z6 (QT p) _)
      (Z6 (QT p) _)
  · have c4  : (t : ℚ) ≤ p := by exact_mod_cast g0   p hp
    have eg := s6.trans_le c4
    calc
      localIndex p ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        unfold localIndex
        rw [div_le_div_iff₀ (Qz (show (0 : ℚ) < p by linarith) _) (Zc.mpr eg),
          geom_sum_mul, pow_succ]
        linarith
      _ ≤ (t : ℚ) / ((t : ℚ) - 1) := by
        rw [div_le_div_iff₀ (Zc.mpr eg) (Zc.mpr s6)]
        nlinarith
  · rw [Finset.prod_const]
    exact pow_le_pow_right₀ u9 j4
theorem freshPrimeBudget_of_coprime_completion {u v t P r : ℕ}
    (c0 : u.Deficient) (i4 : u.Coprime v) (w1 : (u * v).Abundant)
    (ht : 1 < t) (hP : 2 * r ≤ P) (m7 : P ≤ t)
    (j4 : v.primeFactors.card ≤ r) (g0 : ∀ p ∈ v.primeFactors, t ≤ p) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hu := Nat.pos_of_mul_pos_right w1.pos
  have hv := ZA w1.pos
  have ex := Nat.abundant_iff_two_lt_abundancyIndex.mp w1
  have e6 : (u * v).abundancyIndex = u.abundancyIndex * v.abundancyIndex := by
    simp only [Nat.abundancyIndex, i4.sum_divisors_mul, Nat.cast_mul, div_mul_div_comm]
  rw [e6] at ex
  have co : 0 ≤ u.abundancyIndex := by unfold Nat.abundancyIndex; positivity
  exact freshPrimeBudget hu c0 ht hP m7
    (ex.trans_le   (Qh
      (abundancyIndex_le_pow_of_fresh_primes hv ht j4 g0) co))
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
private def primeLayers (p : ℕ) (full : List ℕ) : ℕ → List ℕ
  | 0 => []
  | e + 1 => primeLayers p full e ++ full.map (p ^ e * ·)
def primePowerProperDivisorList (u p e : ℕ) (ds : List ℕ) : List ℕ :=
  primeLayers p (ds ++ [u]) e ++ ds.map (p ^ e * ·)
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
  intro d hd d' n4 b2
  obtain ⟨j, hj, b, hb, rfl⟩ := mem_primeLayers.mp hd
  obtain ⟨b', _, rfl⟩ := Q1.mp n4
  have f1 : p ^ (j + 1) ∣ p ^ e * b' :=
    (Zq p (Zv hj)).trans (Qg _ _)
  rw [← b2, pow_succ] at f1
  exact f8 b hb ((Ze (Qz hp j)).mp f1)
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
  have da : full.Nodup := by
    apply QB.mpr
    refine ⟨b6, by simp, ?_⟩
    intro b hb c hc jp
    rw [List.mem_singleton.mp hc] at jp
    exact t7 (jp ▸ hb)
  have v3 (b : ℕ) (hb : b ∈ full) : b ∣ u :=
    QK (f8 ▸ List.mem_toFinset.mpr hb)
  have d4 (b : ℕ) (hb : b ∈ full) : ¬ p ∣ b := λ hd ↦ i0 (hd.trans (v3 b hb))
  have y0 (j : ℕ) : (primeLayers p full j).Nodup := by
    induction j with
    | zero => simp [primeLayers]
    | succ j ih => exact nodup_append_primeLayer hp.pos d4 ih da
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
          _ ≤ p ^ j * u := Qb _ (Qj hu m1)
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
    (h : PrefixGapBound G ds) (jt : G ≤ H) : PrefixGapBound H ds := by
  induction ds generalizing G H with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, a3⟩ := h
    exact ⟨hd.trans jt, ih a3 (Qe jt d)⟩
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
    have io : max f (p ^ e * f - s * (∑ i ∈ range e, p ^ i)) ≤ H := by
      rw [Nat.geomSum_eq hp.two_le]
      exact le_max_left _ _
    have gn : p ^ (e + 1) * g - s * (∑ i ∈ range (e + 1), p ^ i) ≤ H := by
      rw [Nat.geomSum_eq hp.two_le]
      exact le_max_right _ _
    have hb (j : ℕ) (hj : j < e + 1) : p ^ j * f - full.sum * (∑ i ∈ range j, p ^ i) ≤ H := by
      rw [v2]
      exact (layerGap_le_endpoints hp.one_lt.le (Nat.le_of_lt_succ hj)).trans io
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
      ⟨λ x hx ↦ hv.1 x (Qk _ hx), (Q0.mp hv.2).2⟩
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
  have bq := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (bq.map Prod.fst).nodup_iff.mp o8
    exact (Z4.mp hd).1
  have d4 (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨f4, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp f4.1 d4), ?_⟩
  have g7 := (bq.map (λ x ↦ x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using g7
theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (a2 : lo ≤ hi)
    (f7 : hi ≤ ∑ d ∈ n.properDivisors, d)
    (y3 : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases o6 : x ≤ hi
  · exact h x hx o6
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
  have n9 : a ≤ b := (Qt b7).mp (ZI (QP _ _) h)
  have hd := Qb (b - a) hu
  have hb := Qd n9
  have fi := congrArg (· * base) hb
  have cd := congrArg (· * u) hb
  rw [Nat.add_mul] at fi cd
  omega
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
  have n8 : 0 < delta := by dsimp [delta, T] at *; omega
  have oh : 0 < M := Zo hM n8
  have bd := Qj n8 hM
  have ⟨w7, s3⟩ :=
    freshPrimeBudget_of_coprime_completion c0 i4 hA hp.one_lt hP.le m7 j4 g0
  change delta * p < 2 * r * u at w7
  change (P - 2 * r) * u < P * T at s3
  have ob : (2 * r * G * P) * u + M * (k * P) ≤ (M * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le b7 d7
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using d1.1
  have fi  : p * G + k ≤ T := by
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
  have cd  : u + k ≤ (p + 1) * T := by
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
  refine ha a4 (by dsimp [k] at fi; omega) ?_ a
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
    · rcases (QR (b8 y (by simp))).mp (hp.dvd_of_dvd_pow h) with h | h
      · exact (hp.ne_one h).elim
      · exact ⟨y, by simp, h.symm⟩
    · obtain ⟨q, hq, he⟩ := ih (λ x hx ↦ b8 x (Qk _ hx)) h
      exact ⟨q, Qk _ hq, he⟩
theorem primeFactors_card_number_le {ys : Coordinates} (hv : ∀ x ∈ ys, x.1.Prime) :
    (number ys).primeFactors.card ≤ ys.length := by
  have b4 : (number ys).primeFactors ⊆ (ys.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨x, hx, he⟩ := coordinatePrime_dvd_exists
      (Nat.prime_of_mem_primeFactors hp) hv (Nat.dvd_of_mem_primeFactors hp)
    exact List.mem_toFinset.mpr (Q1.mpr ⟨x, hx, he⟩)
  exact (card_le_card b4).trans (by simpa using List.toFinset_card_le (ys.map Prod.fst))
theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (jf : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, b1⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans jf, b1.trans_le (Qj hv jf)⟩
private theorem tailFits_mono_start {xs : Coordinates} {p q : ℕ} (d7 : p ≤ q)
    (h : TailFits q xs) : TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨u, e⟩ := x
    exact ⟨d7.trans h.1, h.2⟩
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
      ⟨λ x hx ↦ hv.1 x (Qk _ hx), (Q0.mp hv.2).2⟩
    have nm : 1 ≤ e := by omega
    have g7 : 1 < number ((p, e) :: ys) := by
      rw [number_cons]
      have hw : p ≤ p ^ e := by simpa using Ql hp.pos nm
      exact (hp.one_lt.trans_le hw).trans_le (Qn _ (number_pos m2.1))
    have c0 : u.Deficient := b0 u (Nat.mem_properDivisors.mpr
      ⟨Qg _ _, by simpa using Qf g7 hu⟩)
    have hM := Z1 t1 g3
    have gq (q : ℕ) (hq : q ∈ (number ((p, e) :: ys)).primeFactors) : p ≤ q := by
      obtain ⟨x, hx, jd⟩ := coordinatePrime_dvd_exists (Nat.prime_of_mem_primeFactors hq)
        hv.1 (Nat.dvd_of_mem_primeFactors hq)
      rcases Q2.mp hx with rfl | hx
      · exact jd.symm ▸ le_rfl
      · exact jd ▸ ((Q0.mp hv.2).1 x hx).le
    have i0 : u.Coprime p := by
      apply i4.of_dvd_right
      rw [number_cons]
      exact (ZD p (by omega : e ≠ 0)).trans (Qg _ _)
    have hc : Covered (u * p ^ e).properDivisors C
        ((∑ d ∈ (u * p ^ e).properDivisors, d) - C) :=
      lift m1 m7 hp (hp.coprime_iff_not_dvd.mp i0.symm) c0
        i4 hA ((primeFactors_card_number_le hv.1).trans hr) gq hM
        (gapUpTo_of_central_and_low hG f5 a4 d5) a4
    let u' := u * p ^ e
    have t7 : 0 < u' := Qm hu (Qz hp.pos _)
    have f3 : u ∣ u' := Qg _ _
    have b4 := properDivisors_subset_of_dvd t7 f3
    have b2 : u * number ((p, e) :: ys) = u' * number ys := by
      rw [number_cons, Nat.mul_assoc]
    rw [b2] at hA b0 ⊢
    apply ih (m1.trans (Qj t7 f3)) m2 _ _ _ hA b0 _ _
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
  intro m v T a4 i5 o1 q1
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
  have cn : v ∉ m.properDivisors := λ h ↦ m8 (Nat.mem_properDivisors.mp h).1
  have cx : m ∉ insert v m.properDivisors := by
    intro h
    rcases QH.mp h with he | ae
    · exact s5 he.symm
    · exact Nat.self_notMem_properDivisors ae
  have dc := subsetSumIntervalInsert cn a4 (by omega : C + v ≤ T - C + 1)
  have kq := subsetSumIntervalInsert cx dc (by omega : C + m ≤ T - C + v + 1)
  have af : Covered (insert m (insert v m.properDivisors)) C (T + v + m - C) := by
    rwa [show T + v + m - C = T - C + v + m by omega]
  have p1 {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, e ≠ 1 ∧ d = v * e := by
    obtain ⟨e, he, b2⟩ := Q1.mp (List.mem_toFinset.mp hd)
    have jm := ZS.mp (f9 ▸ List.mem_toFinset.mpr he)
    exact ⟨e, jm.2, jm.1, b2.symm⟩
  have aj : Disjoint (insert m (insert v m.properDivisors)) ws.toFinset := by
    apply Q3.mpr
    intro d hd n4
    obtain ⟨e, _, he, rfl⟩ := p1 n4
    rcases QH.mp hd with ae | hd
    · exact m8 ⟨e, ae.symm⟩
    rcases QH.mp hd with m2 | hd
    · apply he
      apply mul_left_cancel₀ hv.ne'
      simpa only [mul_one] using m2
    · exact m8 ((Qg v e).trans (Nat.mem_properDivisors.mp hd).1)
  have dn : ws.Nodup := b6.map (mul_right_injective₀ hv.ne')
  have g9 : v * (G + 1) + 2 * C ≤ T + v + m + 1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have fd := cover_of_fresh_prefixGapBound af dn aj (d8.scale v) g9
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
  exact cover_mono b4 fd
theorem cover_coprime_prime_power_alternate {u q C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (j6 : ¬ q ∣ u) (hC : 0 < C)
    (d8 : GapUpTo u G) :
    let T := ∑ d ∈ u.properDivisors, d
    Covered u.properDivisors C (T - C) →
    q + 2 * C ≤ T + 1 →
    u + 2 * C ≤ T + q + 1 →
    q * G + 2 * C ≤ T + u + 1 →
    ∀ a : ℕ, Covered (u * q ^ a).properDivisors C ((∑ d ∈ (u * q ^ a).properDivisors, d) - C) := by
  intro T a4 i5 o1 q1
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
  have o2 {x y : ℕ} (h : x + 2 * C ≤ y + 1) : q * x + 2 * C ≤ q * y + 1 := by
    have hm := Qb q (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Qr (2 * C - 1) hq.pos
    omega
  have bb   (a : ℕ) : Covered (M a).properDivisors C (S a - C) ∧
      V a + 2 * C ≤ S a + 1 ∧ M a + 2 * C ≤ S a + V a + 1 ∧
      V a * G + 2 * C ≤ S a + M a + 1 := by
    induction a with
    | zero => simpa [M, V, S, properSum, T] using ⟨a4, i5, o1, q1⟩
    | succ a ih =>
      obtain ⟨hc, h₁, h₂, h₃⟩ := ih
      have hm : M (a + 1) = q * M a := by unfold M; rw [pow_succ]; ac_rfl
      have hv : V (a + 1) = q * V a := by simp only [V, pow_succ']
      have hs : q * S a ≤ S (a + 1) := properSum_scale_le_fresh_pow hq j6 a
      refine ⟨cover_raise_fresh_pow_alternate (a := a) t7 hq j6
          (QG _ _) f9 f4 hc h₁ h₂ h₃, ?_, ?_, ?_⟩
      · rw [hv]
        exact (o2 h₁).trans (Qe hs 1)
      · rw [hm, hv]
        have hh := o2 h₂
        rw [Nat.mul_add] at hh
        exact hh.trans (Qe (Qe hs _) 1)
      · rw [hv, mul_assoc, hm]
        have hh := o2 h₃
        rw [Nat.mul_add] at hh
        exact hh.trans (Qe (Qe hs _) 1)
  intro a
  exact (bb a).1
end OddWeirdSubproblems
namespace OddWeirdSubproblems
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
  have n9 : a ≤ b := (Qt hb).mp (ZI (QP _ _) h)
  have b7 : c ≤ (b - a) * base := by
    have he := congrArg (· * base) (Qd n9)
    rw [Nat.add_mul] at he
    omega
  have y2 := b7.trans (Qb _ hu)
  have he := congrArg (· * u) (Qd n9)
  rw [Nat.add_mul] at he
  omega
theorem FreshTwoCaseBudget.alternatives {base u T P r C G M p : ℕ}
    (h : FreshTwoCaseBudget base P r C G M) (b7 : 0 < base) (d7 : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (jr : P ≤ p) (hT : T < u)
    (hM : M ∣ u - T) (a9 : (u - T) * p < 2 * r * u)
    (d6 : (P - 2 * r) * u < P * T) :
    (p * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (p + 1) * T + 1) ∨
    (p + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ T + p + 1 ∧
      p * G + 2 * C ≤ T + u + 1) := by
  let k := 2 * C - 1
  let R := (P - 2 * r) * u
  have t6 : 0 < P := by omega
  have n8 : 0 < u - T := by omega
  have cj : 0 < M := Zo hM n8
  have bd : M ≤ u - T := Qj n8 hM
  have js : M * p ≤ 2 * r * u := ((Qc p bd).trans_lt a9).le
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
  have ji  : p + k ≤ T := by
    apply (Qt (Qm cj t6)).mp
    calc
      (p + k) * (M * P) = (M * p) * P + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
      _ ≤ 2 * r * (u * P) + M * (k * P) := by
        simpa only [Nat.mul_assoc] using Qe (Qc P js) _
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
        have hm := Qc (P * T) (Zf jr)
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
  by_cases c9 : p * G + k ≤ T
  · left
    omega
  · right
    have h7      : p * G + k ≤ T + u := by
      apply (Qt (Qm cj t6)).mp
      calc
        (p * G + k) * (M * P) = (M * p) * (G * P) + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
        _ ≤ 2 * r * G * (u * P) + M * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Qe (Qc (G * P) js) _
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
  obtain ⟨hw, m3⟩ | ⟨i5, o1, q1⟩ :=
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
      a4 i5 o1 q1 a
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
  have go : PrimeCoordinates (ss.map Slot.minimum) := by
    change PrimeCoordinates ((ss ++ [(⟨q, 1, false⟩ : Slot)]).map Slot.minimum) at hc
    rw [List.map_append] at hc
    exact primeCoordinates_left hc
  exact h go q a2 f7 hp ho xs ys a1 b8 hw b3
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
        exact ⟨t, Qk _ ht, y6, b2⟩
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
  have n7 : DenseLowSums n.properDivisors C G := (lowDensityOk_sound x7 d5).mono u4
  have ah : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x := by
    intro x hx ai
    obtain ⟨t, ht, hs⟩ := lowModulusOk_sound x7 i7 x hx ai
    exact ⟨t, ht.trans u4, hs⟩
  have hn : 0 < n := number_pos b7.1
  have hu : 0 < u := number_pos h9.1
  obtain ⟨k, hk, b2, f6⟩ := number_of_fits_mul a1.1
  have y8 : u = n * k := b2
  have ep : n ∣ u := ⟨k, y8⟩
  have fo : n ≤ u := Qj hu ep
  have b4 := properDivisors_subset_of_dvd hu ep
  have j8        (q : ℕ) (hp : q.Prime) (hd : q ∣ k) :
      q ∣ n ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, h8, f0⟩ := f6 q hp hd
    obtain ⟨he, d1⟩ := (e3 s hs).resolve_left (by simp [h8])
    have dz : (q, s.exponent) ∈ b.minimum := by
      exact Q1.mpr ⟨s, hs, by simp [Slot.minimum, f0]⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨f4, hq, e5, e4⟩ := erase_coordinate b7 dz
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
  have n6 : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [y8]
    exact cover_mul_existing_prime_factors hn hk hg (v9.symm ▸ hcT)
      (v9.symm ▸ r2) n7 j8
  rw [number_append] at hw b0
  have f8    : Covered (u * number ys).properDivisors C
      ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
    rcases a3 with p5 | ⟨hf, hb⟩
    · have he : ys = [] := Q6.mp (a1.2.2.trans p5)
      simpa [he, number] using n6
    · have bw := hM a1.1 hQ []
      simp only [Z5] at bw
      have g3 : M ∣ ∑ d ∈ u.divisors, d := by rw [← divisorSum_eq h9]; exact bw.2
      have jo := (v9.symm ▸ hcT).trans (Qq b4)
      rcases hb with hb | ⟨_, hb⟩
      · exact cover_fresh_tail hn fo hc hg hf hb p6 a1.2.1 a1.2.2.le
          (coprime_coordinate_concat hv) hw.1 b0 g3 bw.1 jo (n7.mono b4) n6
      · exact cover_fresh_tail_of_twoCaseBudget hn fo hc hg hf hb p6 a1.2.1
          a1.2.2.le (coprime_coordinate_concat hv) hw.1 b0 g3 bw.1
          jo (n7.mono b4) n6
  have e6 : n ∣ u * number ys := ep.trans (Qg _ _)
  have aw := properDivisors_subset_of_dvd hw.1.pos e6
  have hs : divisorSum (xs ++ ys) = ∑ d ∈ (u * number ys).divisors, d := by
    rw [divisorSum_eq hv, number_append]
  have hm := hM a1.1 hQ ys
  rw [number_append, hs] at hm
  apply hw.2
  apply pseudoperfect_of_central_and_modulus hw.1
    (hcn.trans (Qj hw.1.pos e6)) f8 _ hm.1 hm.2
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
namespace OddWeirdSubproblems
open Finset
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
  obtain ⟨g6, ei, hd⟩ := QB.mp b6
  obtain ⟨t, ht, a5⟩ := testBit_subsetBits g6 hbits
  have gc : t ⊆ (number b.minimum).properDivisors := by
    intro d y9
    exact b4 (List.mem_toFinset.mpr (QC _ (List.mem_toFinset.mp (ht y9))))
  have gr : picks.toFinset ⊆ (number b.minimum).properDivisors := by
    intro d y9
    exact b4 (List.mem_toFinset.mpr (Qo _ (List.mem_toFinset.mp y9)))
  have iq : Disjoint t picks.toFinset := by
    refine Q3.mpr (λ d nq fe ↦ ?_)
    exact hd d (List.mem_toFinset.mp (ht nq)) d (List.mem_toFinset.mp fe) rfl
  let u := t ∪ picks.toFinset
  have bk : u ⊆ (number b.minimum).properDivisors := Z2 gc gr
  have or : ∑ d ∈ u, d = (∑ d ∈ t, d) + picks.sum := by
    dsimp [u]
    rw [Zh iq, sum_toFinset_of_nodup ei]
  have close (v : Finset ℕ) (hv : v ⊆ (number b.minimum).properDivisors)
      (hs : divisorSum b.minimum = 2 * number b.minimum + ∑ d ∈ v, d) : b.Closed := by
    apply close_minimum_witness (ds := v.toList) (Finset.nodup_toList v)
    · intro d hm
      exact Nat.mem_properDivisors.mp (hv (Finset.mem_toList.mp hm))
    · simpa only [Finset.sum_toList] using hs
  rcases hshift with rfl | ⟨b3, e5⟩
  · apply close u bk
    omega
  · have q7 : shift ∉ u := by
      intro hm
      have al : shift ∉ seed ++ picks := by simpa using e5
      rcases Zj.mp hm with mc | mq
      · exact al (QC _ (List.mem_toFinset.mp (ht mc)))
      · exact al (Qo _ (List.mem_toFinset.mp mq))
    apply close (insert shift u) (Zm (Nat.mem_properDivisors.mpr b3) bk)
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
      · have ik : (!s'.fixed && oddPrefixPaletteOk b s' G k) = true := by assumption
        have ⟨he, a3⟩ := Prod.mk.inj (Option.some.inj h)
        have ⟨hi, p1⟩ := Prod.mk.inj (Option.some.inj he)
        subst i
        subst s
        obtain ⟨j1, c7⟩ := Zt.mp ik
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
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1
open Finset ArithmeticFunction
namespace OddWeirdFinalPrime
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
      have k := Qh h (show 0 ≤ q-1 by omega)
      have w := Qx (show 0 ≤ g by omega) (show 0 ≤ q-2 by omega)
      nlinarith only [small,k,w,excess,low,pbound,hL]
    have bigq : 2*L+8*g+8 < q := by
      by_contra! h
      have k := Qh h (show 0 ≤ g by omega)
      nlinarith only [k,small,big,gg,gL,hg]
    by_cases overlap : q ≤ P-2*L+1
    · right; left
      have h := Qx dpos (show 0 ≤ q-1 by omega)
      exact ⟨overlap,by omega,by linarith only [excess,h,hD,bigq,hg,hL]⟩
    · right; right
      have k := Qh hD (show 0 ≤ q-1 by omega)
      exact ⟨low,by nlinarith only [k,excess,overlap,pbound]⟩
theorem four_interval_join {P D q L A : ℤ} (w : q ≤ P-2*L+1) (v : D+2*L-1 ≤ q)
    (lo : L ≤ A) (hi : A ≤ 2*P+D+q-L) :
    (L ≤ A ∧ A ≤ P-L) ∨ (L ≤ A-q ∧ A-q ≤ P-L) ∨
    (L ≤ A-(P+D) ∧ A-(P+D) ≤ P-L) ∨
    (L ≤ A-(P+D+q) ∧ A-(P+D+q) ≤ P-L) := by omega
end OddWeirdFinalPrime
namespace OddWeirdRepeatedFinal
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
theorem nondivisor {P D q : ℤ} (hD : 0<D)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) : ¬D ∣ 2*P := by
  rintro ⟨x,h⟩
  rw [h] at low high
  have a := (mul_lt_mul_iff_right₀ hD).mp low
  have b := (mul_lt_mul_iff_right₀ hD).mp high
  omega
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
      have k := Qh h (show 0≤g by omega)
      nlinarith only [k,small,big,gg,gL,hg,hL]
    have dcap : D<8*g := by
      by_contra! h
      have k := Qy h (show 0≤q-2 by omega)
      have w := Qx (show 0≤g by omega) (show 0≤q-4 by omega)
      nlinarith only [k,low,small,pl,hL,w]
    exact ⟨qw,by omega,by omega⟩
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
  have neg := Qh (show E j ≤ -1 by omega) qNonneg
  refine ⟨by omega,?_,?_⟩
  · nlinarith only [firstDef,one]
  · rw [next]; linarith only [neg]
end OddWeirdRepeatedFinal
namespace OddWeirdPowerLayers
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
  have left := Qh upper (le_of_lt hr)
  have right := Qh (show k-g+1 ≤ i by omega) (le_of_lt hr)
  rw [mul_add,mul_sub,mul_one] at right
  exact ⟨i,mem,by omega,by omega⟩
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
      exact lt_of_le_of_lt (Qj hm dm) (by simpa using Qw hq hm)
    have scaled : t.image f ⊆ (q*m).properDivisors := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Z0.mp hx
      obtain ⟨div,lt⟩ := Nat.mem_properDivisors.mp (ht hz)
      exact Nat.mem_properDivisors.mpr ⟨QJ q div,Qf lt positive⟩
    have separate : Disjoint s (t.image f) := by
      apply Q3.mpr
      intro x hx o6
      obtain ⟨z,hz,rfl⟩ := Z0.mp o6
      exact hn ((Qg q z).trans (QK (hs hx)))
    refine ⟨s ∪ t.image f,Z2 subset scaled,?_⟩
    rw [Zh separate,sum_image (λ x _ y _ eq ↦ inj eq),Finset.mul_sum]
    simp [f]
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
        exact Nat.mem_properDivisors.mpr ⟨dvd.trans divis,lt_of_lt_of_le lt (Qj pos divis)⟩
      have gt := layers pos divis (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt inclusion hy
      convert gt using 2 <;> ring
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
theorem primePowerCompletionWindow {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s) (ha : 2 ≤ a) (kd : e < s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (s : ℤ) < (2 * m - s : ℤ) * q ∧ (2 * m - s : ℤ) * q < 2 * m := by
  have hi := primePowerCompletionIdentity hq hc hs he
  let Q : ℤ := q
  let S : ℤ := s
  let D : ℤ := 2 * m - S
  let H : ℤ := 2 * m - D * Q
  change H * Q ^ a = S + e * (Q - 1) at hi
  have hQ : 1 < Q := by dsimp [Q]; exact_mod_cast hq.one_lt
  have hE : (e : ℤ) < S := by dsimp [S]; exact_mod_cast kd
  have hS : 0 < S := by have := Int.natCast_nonneg e; omega
  have hH : 0 < H := by
    by_contra! h
    have ht := mul_nonpos_of_nonpos_of_nonneg h (Z6 (by omega : 0 ≤ Q) a)
    have hh := Qx (Int.natCast_nonneg e) (by omega : 0 ≤ Q-1)
    omega
  have f1 : Q ^ 2 ≤ Q ^ a := pow_le_pow_right₀ (by omega) ha
  have m5 := Qh f1 hH.le
  have b2 := Z9 hE (by omega : 0 < Q-1)
  have hl : H * Q * Q < S * Q := by nlinarith [hi, m5, b2]
  have jl : H * Q < S := lt_of_mul_lt_mul_right hl (by omega : 0 ≤ Q)
  change S < D * Q ∧ D * Q < 2 * m
  refine ⟨?_, by dsimp [H] at hH; omega⟩
  by_contra! h
  have e6 := Qx (ZL.mpr h) (by omega : 0 ≤ Q-1)
  dsimp [H, D] at jl e6
  nlinarith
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
  have bo : 1 < (q : ℤ) := by exact_mod_cast hq.one_lt
  have ng : (j : ℤ) < q := by exact_mod_cast hj
  have f1 : (q : ℤ) ^ 2 ≤ (q : ℤ) ^ a := pow_le_pow_right₀ (by omega) ha
  have hH : 0 < H := by
    have hn : H ≠ 0 := by
      intro b2
      have hd : (q : ℤ) ∣ 2 * m := ⟨2*m-s, by dsimp [H] at b2; linarith⟩
      have n4 : q ∣ 2 * m := by exact_mod_cast hd
      rcases hq.dvd_mul.mp n4 with nu | ns
      · have := Qj (by decide : 0 < 2) nu
        obtain ⟨k,hk⟩ := ho
        omega
      · exact (Nat.Prime.not_dvd_one hq) (hc ▸ Nat.dvd_gcd ns (dvd_refl q))
    by_contra! hh
    have fa : H ≤ -1 := by omega
    have c2 := Qy fa (Z6 (by omega : 0 ≤ (q : ℤ)) a)
    have ko := Qy ng.le (by omega : 0 ≤ (q : ℤ)-1)
    nlinarith
  have m5 := Qh f1 hH.le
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
theorem attained_below_of_gapUpTo {n G k : ℕ}
    (d8 : GapUpTo n G) (hG : 0 < G) (hk : k ≤ ∑ d ∈ n.properDivisors, d) :
    ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum n.properDivisors i := by
  let ds := n.properDivisors.sort
  have b6 : ds.Nodup := QG _ _
  have ea : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  have a5 := sum_toFinset_of_nodup b6
  rw [ea] at a5
  have h : ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i :=
    attained_below_of_prefixGap d8.prefixGapBound_sort hG b6 k (a5 ▸ hk)
  rwa [ea] at h
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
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
  have jl : s < D * p := by exact_mod_cast hl
  have fa : D * p < 2 * u := by exact_mod_cast hh
  have n4 : D + s = 2 * u := Qd bl.le
  constructor
  · symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p D]
      omega
  have iden := OddWeird.primePowerCompletionIdentity hp hc (s := s) rfl he
  rw [← hd] at iden
  have e6 : D * p ≤ 2 * u := fa.le
  have k5 : 1 ≤ p := hp.one_lt.le
  exact_mod_cast (show ((2 * u - D * p : ℕ) : ℤ) * (p : ℤ)^a =
      (s : ℤ) + (E : ℤ) * ((p - 1 : ℕ) : ℤ) by
    push_cast [QW e6, QW k5]
    exact iden)
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1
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
    have n9 : n < ∑ d ∈ n.properDivisors, d := hw.1
    dsimp [E]
    omega
  have ak : ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) - 2 * (n : ℤ) = E := by
    rw [Qs, he]
    push_cast
    ring
  by_cases d5 : E < C
  · rcases c9 E nl d5 with ⟨t, ht, a5⟩ | ⟨n0, k6⟩
    · have b4 := properDivisors_subset_of_dvd hw.1.pos (Qg u (p ^ a))
      have iv : (∑ d ∈ t, (d : ℤ)) = (E : ℤ) := by rw [← Nat.cast_sum, a5]
      exact hw.2 (pseudoperfect_of_excess hw.1.pos (ht.trans b4) (iv.trans ak.symm))
    by_cases i5 : a = 1
    · have db : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E := by
        simpa [n, i5] using he
      have e6 : D * p = s - E := lastPrime_dvd_of_excess hp hc db
      exact n0 (Zk ⟨p, e6.symm⟩)
    · have jq : 2 ≤ a := by omega
      have ir : u.Deficient := by change T < u; omega
      obtain ⟨s0, ni⟩ :=
        lastPrime_forced_of_small_excess hp hc jq ir (d5.trans_le mg) he
      have f1 : p ^ 2 ≤ p ^ a := Ql hp.pos jq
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
    have ch : (∑ d ∈ u.properDivisors, (d : ℤ)) = (T : ℤ) := by simp [T]
    have kg : (2 * (G : ℤ) + 1) * (2 * (C : ℤ) + 8 * (G : ℤ) + 8) ≤
        ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [ch]
      exact_mod_cast g9
    have it : (2 : ℤ) ≤ (u : ℤ) - ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [ch]
      omega
    refine certified_prime_power hu hp hc s8 b0 (C : ℤ) (G : ℤ)
      (by omega) (by omega) high kg (λ _ ↦ it) ?_ ?_ hw
    · intro y hy s4
      rw [ch] at s4
      have dk : y = (y.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      obtain ⟨t, ht, s7⟩ := a4 y.toNat (by omega) (by omega)
      refine ⟨t, ht, ?_⟩
      rw [dk, ← Nat.cast_sum, s7]
    · intro k hk nf
      rw [ch] at nf
      have ph : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      obtain ⟨i, hi, pm, t, ht, s7⟩ := attained_below_of_gapUpTo
        (gapUpTo_of_central_and_low hG hT a4 g5) hG (k := k.toNat) (by omega)
      refine ⟨(i : ℤ), ⟨t, ht, ?_⟩, by omega, by omega⟩
      rw [← Nat.cast_sum, s7]
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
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
    have o6 : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, o6, ih (λ t ht ↦ hf t (Qk _ ht))]
theorem lastPrimeBoxOk_closes {B G k : ℕ} {b : Box}
    (a6 : lastPrimeBoxOk B b G k = true) : b.ClosedBelow B := by
  dsimp only [lastPrimeBoxOk] at a6
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at a6
  obtain ⟨⟨⟨⟨⟨⟨hu, hG, hC, hD, hr, g9, k5⟩, e7⟩, c6⟩, s1⟩, a3⟩, d5⟩ := a6
  intro xs ys ⟨a8, htailFit, c1⟩ hv hB hw b0
  have h9 : xs = b.minimum := coordinates_eq_of_fixed a8 e7
  subst xs
  have o0 : ys.length = 1 := c1.trans hr
  obtain ⟨⟨p, a⟩, rfl⟩ : ∃ y : ℕ × ℕ, ys = [y] := by
    cases ys with
    | nil => simp at o0
    | cons y rest =>
      have he : rest = [] := Q6.mp (by simpa using o0)
      exact ⟨y, by rw [he]⟩
  obtain ⟨ej, s8, hp, a0, ha, _⟩ := htailFit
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
    · exact Or.inl (λ he ↦ (h.not_ge (he ▸ ej)).elim)
    · refine Or.inl λ he ↦ ?_
      obtain ⟨i, hi⟩ := a0
      rw [← he] at h
      omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem fangLastPrimeRepeatedPilot_closed :
    (⟨[⟨5, 2, true⟩, ⟨7, 1, true⟩, ⟨11, 1, true⟩, ⟨13, 2, true⟩,
       ⟨17, 2, true⟩, ⟨19, 2, true⟩, ⟨23, 1, true⟩, ⟨53, 1, true⟩],
       433, 1⟩ : Box).ClosedBelow (10 ^ 21) :=
  lastPrimeBoxOk_closes (G := 4) (k := 5) (by decide +kernel)
end OddWeirdSubproblems
namespace OddWeirdSubproblems
private def readLastPrimePruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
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
  | @cons a b as bs n9 kj ih =>
    cases i with
    | zero =>
      simp only [splitPivot, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, [], b, bs, rfl, .nil, n9, kj⟩
    | succ i =>
      cases hp : splitPivot as i with
      | none => simp [splitPivot, hp] at hs
      | some triple =>
        obtain ⟨ls, p, rs⟩ := triple
        simp only [splitPivot, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        obtain ⟨oc, ys, x, zs, ny, hy, hx, hz⟩ := ih i hp
        exact ⟨congrArg (List.cons a) oc, b :: ys, x, zs,
          congrArg (List.cons b) ny, .cons n9 hy, hx, hz⟩
private def capCoordinates (room : ℕ) (left : List Slot) (pivot : Slot) (right : List Slot)
    (raise : ℕ) : Coordinates :=
  left.map (exponentCapSlot room) ++
    (pivot.prime, pivot.exponent + raise) :: right.map (exponentCapSlot room)
def capNonabundant (cs : Coordinates) : Bool :=
  decide (divisorSum cs ≤ 2 * number cs)
def jointExponentCapOk (B : ℕ) (b : Box) (i threshold : ℕ) : Bool :=
  match splitPivot (exponentCapSlots b) i with
  | none => false
  | some (left, pivot, right) =>
    let room := exponentBudget B b
    (decide (0 < threshold ∧ threshold ≤ Nat.log pivot.prime room) && !pivot.fixed) &&
      capNonabundant (capCoordinates room left pivot right (threshold - 1)) &&
      capNonabundant (capCoordinates (room / pivot.prime ^ threshold) left pivot right
        (Nat.log pivot.prime room))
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
      _ ≤ _ := Qi (QU hx.2.1 _) c2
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
    have bj : 0 < w := Qz s9 _
    have cy : l ≤ room := (Qn _ bj).trans
      ((Qn _ x8).trans q9)
    have cr : r ≤ room := (Qr _ (Qm y4 bj)).trans q9
    have dp : w ≤ room := (Qr _ y4).trans
      ((Qn _ x8).trans q9)
    have v8 (R e : ℕ) (hl : l ≤ R) (hr : r ≤ R)
        (he : actual.2 ≤ pivot.exponent + e) :
        indexProduct (xs ++ ys) ≤ indexProduct (capCoordinates R left pivot right e) := by
      have y5 := indexProduct_cap hb hl
      have u6 := indexProduct_cap ha hr
      have eh := index_le_of_numericalFit hx he
      rw [x3]
      simp only [capCoordinates, indexProduct, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons] at y5 u6 ⊢
      exact QY y5
        (QY eh u6 (coordinate_prod_nonneg after) (index_nonneg _ _))
        (Qx (index_nonneg _ _) (coordinate_prod_nonneg after))
        (coordinate_prod_nonneg (left.map (exponentCapSlot R)))
    by_cases nz : actual.2 < pivot.exponent + threshold
    · exact ⟨_, v8 room (threshold - 1) cy cr (by omega), a2⟩
    · have k6     : pivot.prime ^ threshold ≤ w := Ql s9  (by omega)
      have s2      : pivot.prime ^ threshold * (l * r) ≤ room := by
        calc
          pivot.prime ^ threshold * (l * r) ≤ w * (l * r) :=
            Qc _ k6
          _ = l * w * r := by ac_rfl
          _ ≤ room := q9
      have q4 : l * r ≤ room / pivot.prime ^ threshold :=
        (QF (Qz s9 _)).2 (by rw [Nat.mul_comm]; exact s2)
      have eu : actual.2 - pivot.exponent ≤ Nat.log pivot.prime room :=
        QS hx.1 dp
      have b7 := hx.2.2.1
      exact ⟨_, v8 _ (Nat.log pivot.prime room)
        ((Qn _ x8).trans q4)
        ((Qr _ y4).trans q4) (by omega), f7⟩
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
namespace OddWeirdSubproblems
private def readJointExponentPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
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
  have jc := k2 hp
  have bh := k2 hq
  have hx : x + s = δ * p := Qd jc.le
  have hy : y + s = δ * q := Qd bh.le
  have ot : x * y + δ * E = 2 * u * s := by
    zify at hδ hx hy he ⊢
    linear_combination
      - (δ : ℤ) * he + ((δ : ℤ) * p * q + s) * hδ +
      (y : ℤ) * hx + ((δ : ℤ) * p - s) * hy
  exact ⟨Q5 hs, Q5 jc, Q5 bh, by omega⟩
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
theorem twoTail_head_le_of_certificate {B u p q E H : ℕ}
    (hp : p.Prime) (hq : q.Prime) (c4 : p < q) (d8 : p + 2 ≤ q)
    (j5 : u.Coprime p) (j2 : u.Coprime q)
    (fe : (u * p).Deficient) (nr : (u * q).Deficient)
    (he : ∑ d ∈ (u * p * q).divisors, d = 2 * (u * p * q) + E)
    (im : 0 < E) (a7 : u * p * q < B)
    (r2    : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let x := D * (H + 1) - s
      B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x) :
    p ≤ H := by
  by_contra! h
  have f0 : H + 1 ≤ p := h
  rcases r2 with hs | hf
  · exact a7.not_ge (hs.trans (Qi (Qb _ f0)
      ((Qe f0 2).trans d8)))
  · let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    obtain ⟨hD, _, hK, _, mf, _, _⟩ := twoTail_dvd_of_excess hp hq c4 j5 j2 fe nr he
    have hx : D * (H + 1) - s ≤ D * p - s :=
      Zr (Qb D f0) s
    have d7 := hf.trans ((Qi hx hx).trans mf)
    have ju : 0 < D * E := Qm hD im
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
  rcases r2 with jx | hr
  · exact a7.not_ge (jx.trans (Qi (Qb _ a2) hq))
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
theorem twoTail_not_weird_of_filtered_band {u p q C : ℕ}
    (hp : p.Prime) (hq : q.Prime) (c4 : p < q)
    (j5 : u.Coprime p) (j2 : u.Coprime q)
    (z4 : Odd u) (n3 : Odd p) (w5 : Odd q)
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
    · obtain ⟨i7, h4⟩ := twoTail_excess_congruences hs z4 n3 w5 he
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
  have ez : p * G + 2 * C ≤ T + 1 :=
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
  have fr := Qr loss hp
  have ef     : u * p + 2 * C ≤ (q + 1) * (p * T + s) + 1 := by
    have g2    : p * ((p + 1) * T) ≤ (q + 1) * (p * T + s) := by
      calc
        p * ((p + 1) * T) = (p + 1) * (p * T) := by ac_rfl
        _ ≤ (q + 1) * (p * T + s) :=
          Qi (Zf c4.le) (QP _ _)
    omega
  simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
  refine ⟨⟨ez, u3⟩, ?_⟩
  rw [number_append, divisorSum_append]
  rw [show number [(p, 1)] = p by simp [number],
    show divisorSum [(p, 1)] = 1 + p by simp [divisorSum, powerSum]]
  change (q * G + 2 * C ≤ s * (1 + p) - u * p + 1 ∧
    u * p + 2 * C ≤ (q + 1) * (s * (1 + p) - u * p) + 1)
  rw [hT]
  exact ⟨t9, ef⟩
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
  have ie : i ∈ List.range ((H - L) / 2 + 1) := by
    apply Za.mpr
    dsimp [i]
    omega
  unfold twoTailRemaindersOk at a6
  have check := Zz.mp (Zz.mp a6 E hE) i ie
  exact Q4 (by simpa only [hi] using check)
theorem twoTail_no_weird_of_prefix_band {b : Box} {L H Q G k p q : ℕ}
    (o5 : PrimeCoordinates b.minimum)
    (f8 : PrimeCoordinates (b.minimum ++ [(p, 1), (q, 1)]))
    (j5 : (number b.minimum).Coprime p) (j2 : (number b.minimum).Coprime q)
    (z4 : Odd (number b.minimum)) (hL : Odd L)
    (hp : p.Prime) (hq : q.Prime) (n3 : Odd p) (w5 : Odd q)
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
  intro pre data C u s T hC hG fp f5 g8 a7 a3 c6 g5 k9 n0
  have a5 := properSum_of_validCoordinates o5
  have hs : u ≤ s := by
    have s7 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    rw [← divisorSum_eq o5] at s7
    change s = _ at s7
    omega
  obtain ⟨a4, b6, g6⟩ :=
    prefixCoverFromData o5 c6 f5 hC hG g5 k9
  have kk : 2 * C ≤ ∑ d ∈ u.properDivisors, d := by
    have hp := primeCoordinates_left ((Zp k b.minimum).symm ▸ o5 :
      PrimeCoordinates (b.minimum.take k ++ b.minimum.drop k))
    have c8 : number pre ∣ u := by
      dsimp only [u, pre]
      conv_rhs => rw [← Zp k b.minimum, number_append]
      exact Qg _ _
    have b4 := properDivisors_subset_of_dvd (number_pos o5.1) c8
    have c9 := properSum_of_validCoordinates hp
    exact (c9.symm ▸ f5).trans (Qq b4)
  have hd := (lowDensityOk_sound b6 g5).mono g6
  have cv := liftPairOk_of_endpoints hC hs k7 p4 u8 c4 hp.pos g8 a7 a3
  have r0 := knownTailLiftOk_sound f8 hC hG kk hd
    (a5.symm ▸ a4) cv
  have g7 : number (b.minimum ++ [(p, 1), (q, 1)]) = u * p * q := by
    rw [number_append]
    simp only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one,
      Nat.mul_assoc, u]
  rw [g7] at r0
  apply twoTail_not_weird_of_filtered_band hp hq c4 j5 j2 z4 n3 w5 j3
    (fp.trans ((Qn _ hp.pos).trans (Qn _ hq.pos)))
    r0
  dsimp only
  rw [← divisorSum_eq o5]
  intro E hE r5 hM h4
  rcases twoTailRemaindersOk_sound hL n3 k7 p4 n0 E r5 hM h4 with m4 | hn
  · obtain ⟨t, ht, a5⟩ := testBit_subsetBits b6 m4
    exact Or.inl ⟨t, ht.trans g6, a5⟩
  · exact Or.inr hn
end OddWeirdSubproblems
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
  intro p u2 b1 hp n3
  let b : Box := ⟨ss, start, 2⟩
  have x5 : p < nextThreshold b := by
    by_contra! hn
    have b7 : Odd (max b.next (nextThreshold b)) := by
      rcases le_total b.next (nextThreshold b) with hh | hh
      · simpa only [ZB hh] using nextThreshold_odd b
      · simpa only [ZH hh] using a0
    exact b1.not_ge (firstAllowedOdd_le_prime b7 n3 hp (max_le u2 hn) 32)
  apply closedBelow_of_closed
  apply close_nondeficient_squarefree_prefix (by decide)
  have c2 := threshold_odd_product_le n3 x5 c0
  have b2 := congrArg (· * p) (Qd c0.le)
  let m := number (ss.map Slot.minimum)
  let s := divisorSum (ss.map Slot.minimum)
  change (2 * m - s) * p ≤ s at c2
  change ((2 * m - s) + s) * p = (2 * m) * p at b2
  change 2 * m * p ≤ s * (1 + p)
  rw [Nat.add_mul] at b2
  rw [Nat.mul_add, Nat.mul_one]
  omega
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
    have bt : p * p ≤ p ^ a := by
      simpa only [pow_two] using Ql hp (show 2 ≤ a by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      calc
        u * p * q * L = u * (p * L) * q := by ac_rfl
        _ ≤ _ := Qi (Qb _
          ((Qb _ hL).trans bt)) mj
    exact a7.not_ge (a2.trans hh)
  · by_contra! h
    have mn : q * q ≤ q ^ e := by
      simpa only [pow_two] using Ql hq (show 2 ≤ e by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      rw [Nat.mul_assoc (u * p) q L]
      exact Qi (Qb _ z8)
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
  have h9 : xs = b.minimum := coordinates_eq_of_fixed a8 hf
  subst xs
  have o0 := c1.trans hr
  obtain ⟨p, a, q, e, rfl⟩ : ∃ p a q e, ys = [(p, a), (q, e)] := by
    cases ys with
    | nil => simp at o0
    | cons first ys =>
      obtain ⟨p, a⟩ := first
      cases ys with
      | nil => simp at o0
      | cons second rest =>
        obtain ⟨q, e⟩ := second
        have he : rest = [] := Q6.mp (by simpa using o0)
        exact ⟨p, a, q, e, by rw [he]⟩
  obtain ⟨k7, s8, hp, n3, ha, c4, mm, hq, w5, he, _⟩ := ht
  have g7 : number (b.minimum ++ [(p, a), (q, e)]) =
      number b.minimum * p ^ a * q ^ e := by
    rw [number_append]
    simp only [number_cons, show number [] = 1 from rfl, Nat.mul_one, Nat.mul_assoc]
  rw [g7] at a7 hw b0
  have v4 : (tailPrimeFloor b.next b.remaining).prod ≤ p * q := by
    rw [hr]
    have o7 : TailFits b.next [(p, 1), (q, 1)] :=
      ⟨k7, s8, hp, n3, by decide, c4, mm, hq, w5, by decide, trivial⟩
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
  obtain ⟨⟨⟨⟨⟨hC, hG, fp, f5, g8, hsizeLift, a3, htailCut⟩,
    c6⟩, hdens⟩, k9⟩, n0⟩ := r4
  have ax : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [hs, ← twoTail_sigma hp hq r8 j5 j2]
    exact x0
  have u8 := twoTail_larger_le_of_certificate k7 r8 c0.le hL j9 a7 ax htailCut
  exact twoTail_no_weird_of_prefix_band p8 hv j5 j2 z4 a0 hp hq n3 w5
    k7 p4 u8 r8 j3
    hC hG fp f5 g8 hsizeLift a3 c6 hdens k9 n0 hw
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
namespace OddWeirdSubproblems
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
  have eo : Odd (p + 2) := by
    obtain ⟨i, hi⟩ := ho
    exact ⟨i + 1, by omega⟩
  simp only [threeTailHeadOk, mayBeOddPrime_of_prime hp, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((a7 | g0) | n2) | r4
  · exact closeBelow_of_ranked_minimum_ge eo a7
  · exact closedBelow_of_closed (close_nondeficient_squarefree_prefix (by decide) g0) B
  · exact exponentCapOk_closes bt eo n2
  · exact twoTailBandOk_closes bt eo r4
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
private def sharedExponentBudgetAux (done : Coordinates) (room : ℕ) : List Slot → Bool
  | [] => capNonabundant done
  | s :: ss =>
    capNonabundant (done ++ (s :: ss).map (exponentCapSlot room)) ||
      (List.range (maxIncrement s room + 1)).all λ e ↦
        sharedExponentBudgetAux (done ++ [(s.prime, s.exponent + e)])
          (room / s.prime ^ e) ss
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
      refine (Qh (indexProduct_cap (.cons hx hf) hc)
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
      have de := Zz.mp i2 e
        (Za.mpr (ZN he))
      let y := (s.prime, s.exponent + e)
      have g8 : index x.1 x.2 ≤ index y.1 y.2 :=
        index_le_of_numericalFit hx (QM hx.2.2.1).ge
      have c2 : indexProduct (done ++ y :: xs) ≤ 2 := by
        simpa only [List.append_assoc, QN] using ih s2 de
      have t2 : indexProduct (done ++ x :: xs) ≤ indexProduct (done ++ y :: xs) := by
        rw [indexProduct_append, indexProduct_append]
        apply Qh _ (coordinate_prod_nonneg done)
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
  have ci : 0 ≤ P := Finset.prod_nonneg λ i _ ↦ hq i
  have cl : 0 < D := Finset.prod_pos λ i _ ↦ w6 i
  have nv : 0 < d := Real.rpow_pos_of_pos cl w
  have je : 0 ≤ w := inv_nonneg.mpr (QT _)
  have hw : (∑ _i : Fin qs.length, w) = 1 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w]
      using mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn : (qs.length : ℝ) ≠ 0)
  have mean_le (f : Fin qs.length → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∏ i, f i) ^ w ≤ ∑ i, w * f i := by
    rw [← Real.finsetProd_rpow Finset.univ f (λ i _ ↦ hf i)]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ (λ _ ↦ w) f
      (λ _ _ ↦ je) hw (λ i _ ↦ hf i)
  have d6 := mean_le (λ i ↦ q i / (q i + 1))
    (λ i ↦ Z7 (hq i) (w6 i).le)
  have p0 := mean_le (λ i ↦ 1 / (q i + 1))
    (λ i ↦ Z7 ZG (w6 i).le)
  rw [Zi, Real.div_rpow ci cl.le] at d6
  rw [Zi, Finset.prod_const_one, Real.div_rpow ZG cl.le,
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
  have gz : p + 1 ≤ d := by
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
  have di : 0 ≤ (z : ℝ) := QT _
  have og : P ≤ (z : ℝ) ^ qs.length := by
    rw [hP]
    exact_mod_cast j0
  have mo : p ≤ (z : ℝ) := by
    calc
      p ≤ ((z : ℝ) ^ qs.length) ^ w := Real.rpow_le_rpow ci og je
      _ = (z : ℝ) := Real.pow_rpow_inv_natCast di hn
  have cz : ((z : ℝ) + 1) * p ≤ (z : ℝ) * d := by
    calc
      ((z : ℝ) + 1) * p = (z : ℝ) * p + p := by rw [add_mul, one_mul]
      _ ≤ (z : ℝ) * p + z := add_le_add_right mo _
      _ = (z : ℝ) * (p + 1) := by rw [mul_add, mul_one]
      _ ≤ (z : ℝ) * d := Qh gz di
  have p3 := pow_le_pow_left₀
    (Qx (add_nonneg di ZG) (Real.rpow_nonneg ci w)) cz qs.length
  change (((z : ℝ) + 1) * (P ^ (qs.length : ℝ)⁻¹)) ^ qs.length ≤
    ((z : ℝ) * (D ^ (qs.length : ℝ)⁻¹)) ^ qs.length at p3
  rw [mul_pow, mul_pow, Real.rpow_inv_natCast_pow ci hn,
    Real.rpow_inv_natCast_pow cl.le hn, hP, hD] at p3
  exact_mod_cast p3
end OddWeirdSubproblems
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
theorem not_deficient_of_tail_mean {fs : Coordinates} {qs : List ℕ} {z : ℕ}
    (hv : PrimeCoordinates (fs ++ qs.map λ q ↦ (q, 1))) (hz : 0 < z)
    (j0 : qs.prod ≤ z ^ qs.length)
    (et : 2 * number fs * z ^ qs.length ≤ divisorSum fs * (z + 1) ^ qs.length) :
    ¬ (number (fs ++ qs.map λ q ↦ (q, 1))).Deficient := by
  have hi := (Qc qs.prod et).trans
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
theorem oldDecrementTailMeanOk_closes {B : ℕ} {b : Box} {i z : ℕ}
    (a6 : oldDecrementTailMeanOk B b i z = true) : b.ClosedBelow B := by
  intro xs ys a1 hv a7 hw b3
  unfold oldDecrementTailMeanOk at a6
  obtain ⟨hz, az, hB, a5⟩ := Q4 a6
  let qs := ys.map Prod.fst
  let ds := decrement b.minimum i
  let ys' := exponentOneCoordinates qs
  have fx : ys'.map Prod.fst = ys.map Prod.fst := by
    simp [ys', qs, exponentOneCoordinates, List.map_map, Function.comp_def]
  have cw      : b.minimum.map Prod.fst = xs.map Prod.fst := by
    have matchesPrimes {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
        (ss.map Slot.minimum).map Prod.fst = xs.map Prod.fst := by
      induction h with
      | nil => rfl
      | cons h _ ih => simp only [List.map_cons, Slot.minimum, h.2.1, ih]
    exact matchesPrimes a1.1
  have m2 : PrimeCoordinates (ds ++ ys') := by
    refine primeCoordinates_of_primes_eq ?_ hv
    simp only [List.map_append, ds, decrement_primes, cw, fx]
  have h9 : number b.minimum ∣ number xs := minimum_dvd a1.1
  have p6 : number ys' ∣ number ys := number_exponentOne_dvd a1.2.1
  have bi := Qj (number_pos (primeCoordinates_left hv).1) h9
  have dj : 0 < number ys := number_pos (λ p hp ↦ hv.1 p (Qo _ hp))
  have bg := Qj dj p6
  have cm : 0 < number ys' :=
    number_pos (λ p hp ↦ m2.1 p (Qo _ hp))
  have c2 : qs.prod ≤ z ^ qs.length := by
    rw [← number_exponentOneCoordinates qs]
    change number ys' ≤ z ^ qs.length
    have hq : qs.length = b.remaining := by simpa [qs] using a1.2.2
    rw [hq]
    by_contra! j7
    apply a7.not_ge
    rw [number_append]
    exact hB.trans (Qi bi ((Zv j7).trans bg))
  have c8 : number (ds ++ ys') ∣ number (xs ++ ys) := by
    rw [number_append, number_append]
    exact Q9 ((decrement_dvd _ _).trans h9) p6
  have b1 : number (ds ++ ys') < number (xs ++ ys) := by
    rw [number_append, number_append]
    exact (Qw az cm).trans_le (Qi bi bg)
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
namespace OddWeirdSubproblems
private theorem prod_le_power {ps : List ℕ} {z : ℕ} (h : ∀ p ∈ ps, p ≤ z) :
    ps.prod ≤ z ^ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      rw [List.prod_cons, List.length_cons, pow_succ']
      exact Qi (h p (by simp)) (ih λ q hq ↦ h q (by simp [hq]))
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
  have dq : PrimeCoordinates (xs ++ zs) := by
    apply primeCoordinates_left (ys := [last])
    rw [List.append_assoc, i2]
    exact hv
  let ps := zs.map Prod.fst
  let slots := zs.map λ y ↦ (⟨y.1, 1, false⟩ : Slot)
  have o4 : List.Forall₂ Slot.Fits slots zs := by
    change List.Forall₂ Slot.Fits (zs.map λ y ↦ ⟨y.1, 1, false⟩) zs
    rw [List.forall₂_map_left_iff, List.forall₂_same]
    intro y hy
    exact ⟨dq.1 y (Qo xs hy), rfl,
      tailExponentPositive a1.2.1 y (b4 hy), by simp⟩
  have r3 : slots.map Slot.minimum = ps.map (λ q ↦ (q, 1)) := by
    simp [slots, ps, Slot.minimum, List.map_map, Function.comp_def]
  have p2 : number (slots.map Slot.minimum) = ps.prod := by
    rw [r3]
    simp [number, List.map_map, Function.comp_def]
  have b8 : PrimeCoordinates (b.minimum ++ ps.map (λ q ↦ (q, 1))) := by
    rw [← r3]
    simpa only [Box.minimum, List.map_append] using minimum_valid (Zn a1.1 o4) dq
  have m6 := minimum_dvd a1.1
  have w0 : ps.prod ∣ number zs := p2 ▸ minimum_dvd o4
  have z3 : 0 < number xs := number_pos (primeCoordinates_left hv).1
  have z1 : 0 < number zs :=
    number_pos λ y hy ↦ dq.1 y (Qo xs hy)
  have ab := Qj z3 m6
  have x2 := Qj z1 w0
  have ek : last.1 ≤ last.1 ^ last.2 := by
    simpa using Ql hp.pos he
  have ag : ps.prod * last.1 ≤ number ys := by
    rw [← i2, number_append]
    exact Qi x2 (by simpa [number] using ek)
  have q4 : ps.prod * last.1 ≤ z ^ b.remaining := by
    by_contra! j7
    apply a7.not_ge
    rw [number_append]
    exact hB.trans (Qi ab ((Zv j7).trans ag))
  have c1 : ps.length = b.remaining - 1 := by
    simp [ps, zs, a1.2.2]
  have w2 : ps.prod ≤ z ^ ps.length := by
    by_contra! j7
    have dh : z < last.1 := by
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
      (Qb _ dh.le))
  have c3 := not_deficient_of_tail_mean b8 hz w2 (by simpa only [c1] using a5)
  have c8 : number (b.minimum ++ ps.map (λ q ↦ (q, 1))) ∣ number (xs ++ ys) := by
    rw [← r3, number_append, p2, number_append, ← i2, number_append]
    exact Q9 m6 (Qp w0 _)
  have cp : number zs < number ys := by
    rw [← i2, number_append]
    have gs : 1 < number [last] := hp.one_lt.trans_le (by simpa [number] using ek)
    simpa using Qf gs z1
  have b1 : number (b.minimum ++ ps.map (λ q ↦ (q, 1))) < number (xs ++ ys) := by
    rw [← r3, number_append, p2, number_append]
    exact (Qi ab x2).trans_lt
      (Qf cp z3)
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
namespace OddWeirdSubproblems
open Finset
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
    exact Qi
      (c4.trans (by simpa using Ql hq.pos he))
      (ih (tailFits_weaken (by omega) ht))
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
        obtain ⟨jr, s8, hp, gp, ha, o7⟩ := ht
        obtain ⟨a2, nk⟩ := hf
        simp only [List.length_cons, Nat.succ.injEq] at c1
        simp only [freshSizeLiftOk, Bool.and_eq_true, decide_eq_true_eq] at a6
        obtain ⟨⟨kl, hGhi⟩, hok'⟩ := a6
        have f7  : p ≤ hi := by
          by_contra! h
          have f1 := QU (show hi + 1 ≤ p by omega) (ys.length + 1)
          have hh := Qi hb (f1.trans
            (suffixPower_le_number (p := p) (ys := (p, a) :: ys)
              ⟨le_rfl, s8, hp, gp, ha, o7⟩))
          rw [number_append] at hB
          exact hB.not_ge (kl.trans (by simpa only [c1] using hh))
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
        have cf : base * lo ≤ number next := by
          rw [hn]
          exact Qi hb (a2.trans hq)
        have s7 : total * lo ≤ divisorSum next - number next :=
          (Qi hs (a2.trans hq)).trans u0
        have dv : T ≤ divisorSum next - number next := by
          simpa using (Qb T w6).trans u0
        have r7 : number next ≤ 2 * (divisorSum next - number next) := by
          calc
            number next = number pre * q := hn
            _ ≤ 2 * T * q := Qc q d6
            _ ≤ _ := by simpa only [Nat.mul_assoc] using Qb 2 u0
        have dx : p * G + 2 * C ≤ T + 1 :=
          (Qe                   (Qc                   G f7) _).trans
            (hGhi.trans (Qe hs 1))
        have dw : number pre + 2 * C ≤ (p + 1) * T + 1 := by
          have pc : 4 * T ≤ (p + 1) * T := Qc T (by omega)
          change 2 * C ≤ T at f5
          change number pre ≤ 2 * T at d6
          omega
        simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨dx, dw⟩, ?_⟩
        apply ih (P := p + 2) (by omega) o7 nk c1
          (by simpa only [next, List.append_assoc, QN] using hB)
          cf s7 (f5.trans dv) r7 hok'
private theorem fixed_core_eq {ss : List Slot} {xs : Coordinates}
    (o4 : List.Forall₂ Slot.Fits ss xs)
    (e7 : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction o4 with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have he : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (e7 s (by simp))).symm
    simp [he, ih (λ t ht ↦ e7 t (Qk _ ht))]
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
    (hCm.trans (Qj hw.1.pos f3)) f8 _ i7.1 i7.2
  intro x hx ai
  obtain ⟨s, bl, a5⟩ := lowModulusOk_sound b6 hlowmod x hx ai
  exact ⟨s, bl.trans (g6.trans b4), a5⟩
end OddWeirdSubproblems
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
namespace OddWeirdSubproblems
theorem cofactor_ge_of_excess_residue {A S E L r t : ℕ}
    (hS : 0 < S) (hL : L ≤ t)
    (hr : S ∣ A * r + E) (ht : S ∣ A * t + E) :
    let M := S / Nat.gcd S A
    L + ((r % M + M - L % M) % M) ≤ t := by
  let M := S / Nat.gcd S A
  change L + ((r % M + M - L % M) % M) ≤ t
  have h0 : 0 < M := Nat.div_pos (Qj hS (QQ _ _))
    (Nat.gcd_pos_of_pos_left _ hS)
  have he : A * t ≡ A * r [MOD S] :=
    Nat.ModEq.add_right_cancel' E
      ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm)
  have i7 : t ≡ r [MOD M] := he.cancel_left_div_gcd hS
  have oz : L % M < M := Nat.mod_lt _ h0
  have a5 : L % M ≤ r % M + M := by omega
  have iz : t ≡ r % M + M [MOD M] := by
    calc
      t ≡ r [MOD M] := i7
      _ ≡ r % M + 0 [MOD M] := by simpa using (Nat.mod_modEq r M).symm
      _ ≡ r % M + M [MOD M] := Nat.ModEq.rfl.add (Nat.modulus_modEq_zero.symm)
  have b4 : t - L ≡ r % M + M - L % M [MOD M] :=
    iz.sub hL a5 (Nat.mod_modEq L M).symm
  have d7 := (show (r % M + M - L % M) % M = (t - L) % M from b4.symm).trans_le
    (Nat.mod_le _ _)
  omega
theorem cofactor_residue_excludes {A S E L H r t : ℕ} (hS : 0 < S)
    (hL : L ≤ t) (hH : t ≤ H) (hr : S ∣ A * r + E)
    (e8   : let M := S / Nat.gcd S A
      H < L + ((r % M + M - L % M) % M)) :
    ¬ S ∣ A * t + E := by
  intro ht
  exact e8.not_ge ((cofactor_ge_of_excess_residue hS hL hr ht).trans hH)
end OddWeirdSubproblems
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
        exact ⟨t, Qk _ ht, y6, b2⟩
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
  have ic : (u : ℚ) ≤ 2 * ((∑ d ∈ u.properDivisors, d : ℕ) : ℚ) := by
    by_contra! hh
    nlinarith [Qx (ZL.mpr hr) (show (0 : ℚ) ≤ u by positivity),
      mul_pos (Zc.mpr hh) hs]
  exact_mod_cast ic
private theorem odd_number_of_factors {xs : Coordinates}
    (h : ∀ x ∈ xs, Odd x.1) : Odd (number xs) := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    rw [number_cons]
    exact (h x (by simp)).pow.mul (ih λ y hy ↦ h y (Qk _ hy))
private theorem odd_of_fits {ss : List Slot} {xs : Coordinates}
    (a8 : List.Forall₂ Slot.Fits ss xs) (h : ∀ s ∈ ss, Odd s.prime) :
    ∀ x ∈ xs, Odd x.1 := by
  induction a8 with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    intro y hy
    rcases Q2.mp hy with rfl | hy
    · exact hx.2.1 ▸ h s (by simp)
    · exact ih (λ t ht ↦ h t (Qk _ ht)) y hy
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
  | e :: o3, r :: residues =>
    let M := S / Nat.gcd S A
    decide (S ∣ A * r + e ∧ H < L + ((r % M + M - L % M) % M)) &&
      cofactorResiduesOk A S L H o3 residues
  | _, _ => false
private theorem cofactorResiduesOk_excludes {A S L H t : ℕ} {o3 residues : List ℕ}
    (hS : 0 < S) (hL : L ≤ t) (hH : t ≤ H)
    (a6 : cofactorResiduesOk A S L H o3 residues = true) :
    ∀ e ∈ o3, ¬ S ∣ A * t + e := by
  induction o3 generalizing residues with
  | nil => simp
  | cons pa o3 ih =>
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
  have gu : Odd n :=
    odd_number_of_factors λ x hx ↦ (List.mem_append.mp hx).elim
      (odd_of_fits a1.1 (λ s hs ↦ (e3 s hs).1) x)
      (odd_of_residue_tail a1.2.1 x)
  obtain ⟨a4, b6, g6⟩ := prefixCoverFromData m9 c6 hpreT hC hG d5 k9
  have cg : (∑ d ∈ m.properDivisors, d) = T := properSum_of_validCoordinates m9
  have g5 : DenseLowSums m.properDivisors C G := (lowDensityOk_sound b6 d5).mono g6
  obtain ⟨extra, am, ck, f6⟩ := residue_number_of_fits_mul a1.1
  change u = m * extra at ck
  have es : m ∣ u := ⟨extra, ck⟩
  have b4 := properDivisors_subset_of_dvd hu es
  have fn := properSum_of_validCoordinates h9
  have av : T ≤ divisorSum xs - u := cg ▸ fn ▸ Qq b4
  have r7 : u ≤ 2 * (divisorSum xs - u) :=
    fn ▸ properSum_ratio_of_dvd hm hu es cg.symm d6
  have j8 (q : ℕ) (hp : q.Prime) (hd : q ∣ extra) :
      q ∣ m ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] m).divisors, d) + 1 := by
    obtain ⟨s, hs, h8, f0⟩ := f6 q hp hd
    obtain ⟨he, d1⟩ := (e3 s hs).2.resolve_left (by simp [h8])
    have dz : (q, s.exponent) ∈ b.minimum := by
      exact Q1.mpr ⟨s, hs, by simp [Slot.minimum, f0]⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨f4, hq, e5, e4⟩ := erase_coordinate m9 dz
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
  have dd : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [ck]
    exact cover_mul_existing_prime_factors hm am hG (cg.symm ▸ f5)
      (cg.symm ▸ a4) g5 j8
  have a3 : knownTailLiftOk C G xs ys = true :=
    freshSizeLiftOk_sound hP a1.2.1 (tailPrimeFloor_correct a0 a1.2.1 _)
      (by rw [tailPrimeFloor_length, a1.2.2]) a7 (Qj hu es) av
      (f5.trans av) r7 d4
  have f8 := knownTailLiftOk_sound hv hC hG (fn.symm ▸ f5.trans av)
    (g5.mono b4) dd a3
  have y7 : n = m * (extra * number ys) := by
    change number (xs ++ ys) = _
    rw [number_append]
    change u * number ys = _
    rw [ck, Nat.mul_assoc]
  have ca : m ∣ n := ⟨_, y7⟩
  have pp : C ≤ n := hCm.trans (Qj hn ca)
  have gh := properDivisors_subset_of_dvd hn ca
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
        exact ⟨ds, f9.trans (g6.trans gh), hs⟩
      · have ig := mem_cofactorHoles hE r5 hM (odd_excess_mod_four gu e7)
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
        exact (cofactorResiduesOk_excludes hS hL hH hresidue E ig z7).elim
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
namespace OddWeirdSubproblems
theorem pseudoperfect_of_fangSpecifiedPrefix {n next remaining : ℕ} {ss : List Slot}
    (root : Box.ClosedBelow ⟨ss, next, remaining⟩ (10 ^ 21))
    (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (b3 : ∀ d ∈ n.properDivisors, d.Deficient)
    (o4 : ∀ s ∈ ss, Slot.Fits s (s.prime, n.factorization s.prime)) (b9 : 2 < next)
    (j4 : n.primeFactors.card = ss.length + remaining)
    (cq : (ss.map Slot.prime).Pairwise (· < ·))
    (cu : n.primeFactors.filter (· < next) = (ss.map Slot.prime).toFinset) :
    n.Pseudoperfect := by
  let tailPrimes := n.primeFactors.filter (next ≤ ·)
  have memSmall (p : ℕ) : p ∈ ss.map Slot.prime ↔ p ∈ n.primeFactors ∧ p < next := by
    rw [← List.mem_toFinset, ← cu, Zx]
  have memLarge (p : ℕ) : p ∈ tailPrimes.sort ↔ p ∈ n.primeFactors ∧ next ≤ p := by
    simp only [tailPrimes, Finset.mem_sort, Zx]
  have gi    : n.primeFactors.sort = (ss.map Slot.prime) ++ tailPrimes.sort := by
    apply n.primeFactors.sortedLT_sort.pairwise.eq_of_mem_iff
    · refine Qv.mpr ⟨cq, tailPrimes.sortedLT_sort.pairwise, ?_⟩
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
    simp only [primeCoordinates, gi, List.map_append, List.map_map, Function.comp_def, xs, ys]
  have b8 : PrimeCoordinates (xs ++ ys) := by
    rw [← d2]
    exact ⟨λ x hx ↦ (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  have e3 : List.Forall₂ Slot.Fits ss xs := by
    change List.Forall₂ Slot.Fits ss (ss.map λ s ↦ (s.prime, n.factorization s.prime))
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact o4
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
    (bp : ∀ p ∈ ps, Nat.Prime p ∧ p < next ∧ p ∈ ([3, 5, 7, 11, 13] : List ℕ)) :
    n.primeFactors.filter (· < next) = ps.toFinset := by
  ext p
  simp only [Zx, Nat.mem_primeFactors, ne_eq, List.mem_toFinset]
  constructor
  · rintro ⟨⟨hp, c8, _⟩, b1⟩
    have en : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr c8)
    have h2 := hp.two_le
    have ou : p < 17 := lt_of_lt_of_le b1 b9
    have c9     : p ∈ ([3, 5, 7, 11, 13] : List ℕ) := by
      have : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
        interval_cases p
        all_goals first
          | exact absurd rfl en
          | exact absurd hp (by decide)
          | omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    exact (d3 p c9 b1).mp c8
  · intro br
    obtain ⟨hp, b1, c9⟩ := bp p br
    exact ⟨⟨hp, (d3 p c9 b1).mpr br, ho.pos.ne'⟩, b1⟩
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
theorem sub_H1 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  have cert259 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨43,1,true⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      18 171 0x6b5b7b105c6d4bb0203c0ed0dd1030300890303000057dbb3a4d159b5abee9b023cc2a8fa0580df030300892c000c4b01071401113901062d010183020c16031437102e0f24150f0b01010e0502000000007f19000507017e04020004000908010c43017102182e32080d013012060f060318120401010112051600071a010000000003036d04010000630c000507016204020000050006040100800303060003030609001e0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have cert260 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert259 (.nil))
      17 259 0x3032ccff4eab7eb1fb9839485b90204ca910fca04bb160006190142c5888af978ead7ebd30201c4f3e866940fd313000801ad0102c55b00820dafd8efcab30101b492e861db1200082701060d01018652008205000a4001399e918b0163a9e34deb0a000628010501001301ac0104b3ebc104f0e5eb0201f9ad0adc030300890303030305000303050005d2f18108dad4ab02019d8608d30303008925a3d3cda9bb0148b1fc42b93a0006180124e6ccec996ad79be3b30221af84c103feb6030300890000030355021f0a3a1f0228071e181701010c0502000000005330000507015204020004000b080100800303060003030609000d0f01030302000f0101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have cert261 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨41,2,true⟩],47,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      21 280 0x1c6a2bbc502cdb0da9702049bd20ef9030300890ad9ca9b8bab15fd89828ef90201c693a966bd030300892b000845010a0e010e7a0101a702130224151e08018120042424250c0501a31400073601a10100063601a00100144101018b02530f243923251e06240443020c0501890203000000000187021c000501940186040200007706000507017604020004001110010604010080030306000303060900110101127e0102b5849ae302f2a6cfa102018bfdad5af0030300890303050002c6a897836ce2dd81026da0b351d10303008925d2e8f8b10132adf7d404f3873900062f01030301d8b5f5b302d3b798910248e4ee47f103030089019d91a9fed934b0b8d4f302268ce5f404ccb7030300892d00110101000100
      (by decide) ⟨23, rfl⟩ (by decide +kernel)
  have cert262 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨37,1,true⟩],59,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      15 219 0x2f3cc8f06eeb6850201b6c209a90303008907b2dcbaf1f5015490c847d11e0006190131dda2b6f701b3d3f096fd0226e3d1ad04a6a0130008018a017701000507017604020300200181010715010529015d04010004000c5a010a01010d019c010303018ce1ef06a1bda5025ea5079d03030089019ee6a6cbce8d34f7b7c3efaf0231addd3b99030300892a000504011114010e08010080030306000303060900093801058be6ff07cbe9d50248dc06b80303008960e4c1c5cf019680829dc50216b091f003c9a003030089030305000303052f000c0101000100
      (by decide) ⟨29, rfl⟩ (by decide +kernel)
  have cert263 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨37,1,true⟩,⟨47,1,true⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      22 112 0x162f0101f90200065401f80402000000000700054801eb040103001a48010e6e01019f020c3b2c2b123118190805019d020300000000019b1700050801019a0402000500050801080c01101e010c0e010a1a010604010080030306000600060601030306000303060700260101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)
  have cert264 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨37,1,true⟩,⟨43,1,true⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      19 148 0x13140115490101e5020f481802313b0b1f01190a0501e302461b0f1e1b270e04040830010c0501df02050000000001dd022b00056401dc04020004000908011b1001154001081a01018b0228220b0117210248301206010c0502120006100100010005280101890401000500051001060c0106000200060a01008003030303060003030600000003037d04011300230101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
  have cert265 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨37,1,true⟩,⟨43,2,true⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      25 108 0x303010600810581080005019b0105800402040008340104b104010005001e4401050c0102830401000000000800055b01f90401000400171001008002000c0e010c160100800200110a010b1701018702000508010186040200000303030306000303060f002c0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have cert266 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨37,1,true⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert262 (.cons cert263 (.cons cert264 (.cons cert265 (.nil)))))
      15 284 0x8dedebf08e7bc950208d6a613a803030089339d8df1af38e09d88e50271f5ac900697ea0303008928000802800105cef0cf07e297c5020586f3110d000501e0010601ac0108680101fcc30300061101fcc204020000000001dad90b0005430101dad8046dad06000552016dac040400000600063c0118c7042d3b100d0402130303090e030c05010003030ca3041800055301091501df020200051001de04020300053c018000000000030303b10401df020100030301d8040315000a0101051c01e8c5df03f1baf50203d4cc0ed90d00063801000003030000000002ebe40500850303030306000303061700072c010fdd9bd9f3c4cf1becd5f0cccbc50202a1e50bc7030300891800060601030305000303050700100101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have cert267 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert260 (.cons cert261 (.nil)))
      13 300 0x3858f99bed2b0eb02b5e4d3dec4b1b90242373303030089119ebf959b9b13bad4edc8c90206ea8811f504e12c000802900101abe1c5e301bef38fe10201ecddc77010000501820168d7e7e6e17ee3b2e3cb024fc3b6fa05dec10303008916000701010504010601d50126df87e896bb3c8fc8e6ffe90202c7910ca303fb14000a420101eeb6fab34fbcfe91026ac2db4fa30f0008700102a1b4fa9303becd86b1025391e8479b030300893fd389d2a10126a99ba804a381030300890026000f4d0101fee1850101e4910aa00a00062901092701b3e0c501018fd708a30303008962eed5f4bd011ec3c5bf03e89c030300891e000604010500030304000c310110f4e5d1aceb51e4bac195f90201afe3099303b00303008918000606010303040003030407000e0101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have cert268 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨31,1,true⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      14 213 0x1cda8c544b8970256e6078403030089018f020c5406013f134810140b3d1212010e050200000000018b02110d1e3b020a0637300c0c0a02010e050189020300007902010045000d0c01197d010504010303050001d0f28545d0d70247e306d3030300890303000056ece1b2950117ac91f803e5ee2500066d0173021d012a403109272202010a05020f00060f0106350171040103001151011f4101030360590082018996b88382ab79b08bd2abb9021edee832c1030300891d000504010001000604010080030306000303060900100101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
  have cert269 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨59,1,true⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      22 169 0x30302bb021a0219603c04202709061a0e02010e051500054301071001b9010008100106610102a504010005000908010b5d01064301e104010000000001d9020a00053401d80402000001b7021c175f3e0818121917070a0501b5020e291b2d3c0507012307170501010e0501b302052b00066301030301b10401000700051001102a010e1a010c1c01030300800400120e01060a0100800303030306000303060b00260101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
  have cert270 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨47,1,true⟩],79,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      24 137 0x6a50200057d0106a40402000006000601a10105c90402e7020100030302e40403000f000908010b1001130183010c1c01196901101b01cf020200053001ce04020004000f400101a5020c0703056902425004010a0502100006100100000000030301a30401000b00051001060c0106000200060a0100800303030306000303060b002a0101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)
  have cert271 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨31,1,true⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert268 (.cons cert269 (.nil)))
      22 229 0x4badcb501be9ee70202d9f00cd0030300890303030305000303050005b3b3f506e1f1a70201d9ec0a98030300890e87dcacd6f70164b4e64ea13a00061a010188ccffd8ed01b6eec4fdcf022ea4abb604d993030300891800065f0105fdd19501ff9b870270c507f30303008933ce90adbdff3fbacf8e94d5023af4c140d603030089000003032b00062801107201019d020e1518213224160e301206010c10000f220197040100000187025410081f100c2f0d0a030a0502150006100100000000030301830401000b00151001080c010608010080030306000303060900260101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have cert272 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨43,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      21 253 0xe01d10102e302380e3022241208242c08060101010e050214000b2001e101000b2001d70401030006019301000003030400070c01bd0401030008540102b50200055401f302041a01961621051d0d06010a0501f1020a2207137d240709120101010c05042100054001ef0100064001ee0100056501e5026d1818230507051306070a0501e31000057201063701e10100053701d50227172c0d4f161e070805020000000001d31300062501d2040200051d010080030303030600030306000c00050d01bb0401000001b90700060d01b80100050d01b1020000030301b00402000001a9021f0c09430d0a051007020a0501a702031f00270101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
  have cert273 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨43,2,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      24 113 0x92401061001b30100087e0100000200050801a304010004000d2f010000029502010000000002910c00050801029004020400064b01180a01060601072d01061701cb0401000001c3020800050a01c2040200000000030301b90401000003030080030306000303061a002a0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
  have cert274 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨43,1,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert272 (.cons cert273 (.nil)))
      14 135 0x30302c8c9fb88afb5099286e1a6efe7020491991397160006190115b695fb86e71fe6fccdd7cd0201b1e3cd7de403030089001800154c010a0e010e32011969010524010601000d4101060a010c3301050f01dd04010000000003c9020000030303c80401e5020100030301e4040400001e000604010080030306000303060900140101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have cert275 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨41,2,true⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      23 154 0x50c01f304010000000600062101eb0401000002c50700062d01c401000e4f01051901910401000003030000028d020100000000028b1300052201028a0402000001fd024201c11a0f1625034920021400075a0101fb0200062301fa01001b2301db010005080101da040200000303030306000c000608010080030306000303060001c30212050a1d1c2c0b0c14050a05021a002b0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)
  have cert276 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨41,1,false⟩],43,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert275 (.nil))
      18 175 0x57a01820187f4adbedf85079af1ad89ffd7020aad98158c030300890303051c00065001076a01139b0200050f01139a02000674010fc102000565010fc00407e5020100030307e0040400001000060401008002000a0a01060401060003030400070c01ed0401030008560106b104010400071001a901000510010300800300073c01870401000003990700060f0198040203000525018f0200000303038e04020a00190101050401030305000400
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have cert277 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨37,1,true⟩],173,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      22 166 0x65a01038502010400055401810202000501bb0180010008019b010901af01124101bf0100064101be0402000002bb021403174f0311341b260502010c051600075c01073301b901000833010c2f0102ab020300051601aa0100072f0100029503000a3101029304010400061901082f0101fd020300051801fc0402000003030080000001fb02010f00061701030301f9040100000303030306000303061100260101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)
  have cert278 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨31,1,true⟩,⟨37,1,false⟩],39,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert277 (.nil))
      21 336 0x6fcb0f507a4f0a702058fec19f40303008910c3bdd1b1e915a498b5bba30201bdcac0019dcb03030089000003032e00082f0110f702000623010ef90200057e010ef80407c7050005200107bc0200087e010b8d02000a20010aa10405930500055e01059004030400070c01c1040100000500062f01079304181f03061304012a1a1c0a0e0005630103c9040304000801b7010303060004000601b501072301e50100072301d50100062301d40402b3020500052e01aa040400000500050f01c504010000000004b7090005220104b6040e2a061a0c021d1a100c04010c0501000303029b1700052601fb0100060f01fa04020300052e01f10100062e01f00401fb0400062e01f80100052e01c502300d0118221107141c010a0503c102030000000003bd020000030303bc0401df020100030301de040400002d000604010080030306000303060900260101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have cert279 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨31,2,true⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      17 145 0x21c0abe10101f39f0bce030300890303100012670101b9021c420d230184242715240a02010c0501b5024915152c393117280c5408010c05040000000001b3022b00052201b204020000019b02021d1c5c415426124c010a0502150006100100000000030301970401000b000910010c1c010c1801050101030600030006080100800303060003030609001c0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
  have cert280 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨31,2,true⟩,⟨43,1,true⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      25 142 0xa4c0102bf0264140f26035c533d060402010c0502bd020c01971103241c2a5f040206010c0504240006100106500102b90200086401140a01125c0101e50204190b2201870a0e06063c0c180c010e0501e3020300001a00070a01e10100090a01d5040100000000030301cb0401000e000f0c0100800303060006000606010303060003030607002c0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)
  have cert281 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨31,2,true⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert279 (.nil))
      22 164 0x3030799b8d0c89b0102dace820187c410000e320109e901850082030308000a20010783750082088cefc585f30101bf8de46bfc1200082101061d010303019f640082169ea4e1ebeb016ea38659dc13000616010500030305002dd5c5f30101a9810a9b10000725010023f4ce9ee30136fccba405e9ca0303008900003ac3e59b014eabb750d10303008922001010010604010080030306000303060900260101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have cert282 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨31,2,true⟩,⟨37,1,true⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      23 108 0x303000002ff02010000000002fd020f00052001fc04020300172001063e01cd0100063e0114400102b902021e1d06260331172440081806040102100502160006100100000000030302b70401000b000f0c01008002000e0a01060601030306000303060700280101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)
  have cert283 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨31,2,true⟩,⟨37,1,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert282 (.nil))
      23 197 0xaf9020300051001f801000e30010aa704030614254722131a17320a050100030305930403000008891b00050801088802000801950106190107df0401000006bf020900050c01be0402000005000567010306a5040105000d6c01056001140a010a4c01094201cf02232c01cb091504232d180606010c0503cd0210032401a155030b5c040a02010c05042400052501c90100062501c8040200051d010080020006040106000303000003af02010000000003ab020000030303aa04021900250101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
  have cert284 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨31,2,true⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert281 (.cons cert280 (.cons cert283 (.nil))))
      19 130 0x4983a5f70105a78e1ca60a00096001150a01094e01070101087a01119601d5008206b9fa8386cb0104b1b3e3019baf14000616010500030305001bafd8f90105a1c116cb03030089030316000644010c1c01030300800400120e01060a0100800303030306000303060b00060c01a50100080c010303048d040106001f0101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have cert305 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩],31,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert267 (.cons cert266 (.cons cert278 (.cons cert276 (.cons cert274 (.cons cert271 (.cons cert270 (.cons cert284 (.nil)))))))))
      21 368 0x3ed3fdaba680bb58dcdbdcdbcde90203da018b5914000836010d83e8c9ddfb0db0c2c0a2a9021beafd21e406f4140006340103030200053201b7f7e5068e87f70203a1d910870d00087c0165c6ab868579b0fb8cd70238a8ccf205f2d1120008029701050f01d1040100000000298b0200000303298a040212000802940114e9040ad102010003030ab404030e001a01e6011880f0d7f788e369c4b69bf798e102018d4d3e13000601890100001183f084b8eb17f590d2b9f9020be6dd16c305ba1600060199014c80c7c2df58b6fcd4f50203b4d8f7018984030300893987fef6a5528ee4bbb70202fcf9930185e7030300891881f2d2f9478ce0afd30202b588f77ffe0303008945c1a49cbb56a1f0f2e90201f69ad278c352000515018bb982b520c9f08ae70201d5f5c9729d0303008903033e8698d3fd53e3c2afff0201a1ec876b9903030089319cb1e99110b490cddb020194c5af68900303008940001401010a0c0103030200090101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  exact box_closedBelow_iff_raw.mp cert305
end
section
namespace FangRankSevenSharedFirstOpenCofactor
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open scoped BigOperators
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
instance (base P r C G M : ℕ) : Decidable (FreshIntervalBudget base P r C G M) := by
  unfold FreshIntervalBudget
  infer_instance
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
instance (base P r C G M : ℕ) : Decidable (FreshTwoCaseBudget base P r C G M) := by
  unfold FreshTwoCaseBudget
  infer_instance
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1
open Finset ArithmeticFunction
namespace OddWeirdFinalPrime
end OddWeirdFinalPrime
namespace OddWeirdRepeatedFinal
end OddWeirdRepeatedFinal
namespace OddWeirdPowerLayers
end OddWeirdPowerLayers
end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1
namespace OddWeird
end OddWeird
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
open scoped BigOperators
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
open Finset
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
namespace OddWeirdSubproblems
end OddWeirdSubproblems
end FangRankSevenSharedFirstOpenCofactor
open FangRankSevenSharedFirstOpenCofactor.OddWeirdSubproblems
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub_H2 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro km bf
  have cert305 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩],31,4⟩ : Box).ClosedBelow (10 ^ 21) := box_closedBelow_iff_raw.mpr km
  have cert378 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨19,1,false⟩],21,3⟩ : Box).ClosedBelow (10 ^ 21) := box_closedBelow_iff_raw.mpr bf
  have cert285 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      14 109 0x3031d9ffdd984bc97014cdc06f00303008900000303160005250100019902500f010b0104021d22030a050197021d2810370922070216490a0504200006100100000000030301950401000b00091001101e010e0e010810010604010080030306000303060900160101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
  have cert286 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      23 123 0x5386c70178a708950303008904aa98e69195013efcc642ee030300891c000504010908010c390101eb0200060f01ea04020000000001e10900060d01e00402000001b7070005080101b604020005000910012c1e0100800200190e0180030303000604010601000504010303000000007102010900250101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
  have cert287 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨47,2,true⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      23 145 0xa3901029f0212012e3111077d120e4a02130c050200000000029b1800050801029a0200087b011e0a01075d01053e0101d3020100000600072801d10401000001c902080d4d03695a0c060e16120a1a11010110051a0007230100000200051301c70401030005130100000001bf050005080101be0402000500090c010608010080030306000303060900280101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)
  have cert288 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert286 (.cons cert285 (.nil)))
      22 178 0x186bfd6c5dda70102f1de0d870d000a2d010827010296fae70101e8ef0a0900051101368feddc8f0131bcf58504edc40d000e27014fe5d7015ce407a30303008928938889a7011cc69fd10484be1900087301066f01796200822af8cc92d1f90120ee97349c03030089140005040111100106040100800303060006000606010303060003030607000f2d010303675f008275d6f6c2df011191a28403b9e803030089030305000303051e001c0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have cert289 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨43,1,true⟩],137,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      24 134 0x2a019b0102b5020e4f081c222005013d0506010c0502b302031500052101b10100062101b004020000029f020922012225171d1620020a051400050f01029b020300050a019a0402000000000303028904010d00115701094701230e01071b01081d0101d5020005080101d404020000060006040100800303060003030609002a0101000100
      (by decide) ⟨68, rfl⟩ (by decide +kernel)
  have cert290 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨43,1,false⟩],45,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert289 (.nil))
      16 158 0x303579ff787d8a70103d6c413ea0e0006140105eba6ab808d01019e88f401828603030089000003031600050101120e010f320101060081000003030bc7040100000e000626010aa5040593050005350105920403040008350103030600040006330100000200050f01f704010000000003e9020000030303e80401fb020100030301f4040400001e0006040100800303060003030609001c0101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
  have cert291 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨41,2,true⟩],173,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      24 140 0x30300800400110a010d7401092d01cd022025154a3e175d032f020a0502cb020300001400073201c904010004000e4901bd02083706044525461d0717134101010e050200140005270100000200050d01b90401000002a10700062301a001001a2301028502000508010284040200000303030306000c0006080100800303060003030609002a0101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)
  have cert292 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨41,1,false⟩],43,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert291 (.nil))
      22 146 0x50190018201e0dbfac0fd97010b88cb15e803030089030305001a951800050f011a94020006600115d9020005510115d8040af702010003030aec0404000f000567011b0a010d3d0107670181010006190104f1020300050a01f004020300070c01a704010300084201049b040100000303030306000c000608010080030306000303060900240101050401030305000400
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
  have cert293 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨37,1,true⟩],253,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      23 146 0xe018701157d0100038d020100000700062401038b0200052401810278550b07041c1e28030818010c0f000f7101ff04010004000e4301f702043509400e0a18122a190c00054301000002f5020500054401f40402000734010a0a01070c01051e01030306000303060002cd02053e16020330174603010a050200000303008000000000030302cb04012800270101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)
  have cert294 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨37,1,true⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert293 (.nil))
      21 212 0x7d7020300050c01d60402030008300107bd0403df0500063001de01000857010b6101060c01d30402000901b30106c10403a3050005270103a00403000005ad020900051001ac04020300061a0106490105a10402d1020600055601d0040303000601820116520104a1021e0b0525230b1d1a06160e0c18010e05049d02031700084301049b04081403290819120410010f0e01020e0501000303028d0403000003031f00070c01092201061e01000003e702010600061901030303e30401000003030080030306000303061300240101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
  have cert295 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨37,1,false⟩],39,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert294 (.nil))
      16 131 0x3030196cabadca3e70103e0ec1ae40f0006140105d7c2f8f6e301018affac01a2f703030089120005060100010006350100000000030301838504010000000050c3020000030350c2041227010b3b0709100f1001010c050100030328a1040400300017100100800200200e01060a0100800303030306000303060b001a0101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have cert296 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],1619,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      33 139 0x621010f93020300050e01920402000400056c01000003030f890401000900141e01e10100091e010b51010080000300061801d101000618010c1a01052101ad0401000400050801061f01008003030600010600810e930c000508010e9204020005000706010303030306000df90800060d01f8040200000df302000003030df2040210003f0101000100
      (by decide) ⟨809, rfl⟩ (by decide +kernel)
  have cert297 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],1495,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert296 (.nil))
      35 97 0x147e0110a50200061101a40402030005430100108f0300050801108e04020005000b1601080e01124401010600810400051a01d10100101a0100800000000003030fb50401000d000514010c060103030600030300800303060b00440101000100
      (by decide) ⟨747, rfl⟩ (by decide +kernel)
  have cert298 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],1375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert297 (.nil))
      34 129 0x303000300053d01138d040104000e720112950200050801129404020005000565010906010d4b01051701d701000a53010106008111c90600060d01c80402000011bb0700061101ba01000611010000119f0400050801119e04020400071e01071801030300800400061001030310f70401000003030303060d00400101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)
  have cert299 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],1239,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert298 (.nil))
      32 226 0x303000017c1060005740117c0040be7020600053301e00100080183010c01e801063701169f0412080608060c0104112314100f000879010b8f0200197901064201e5040af7020500052601f20403000015cb020800052b01ca040c030c0f0218041708040107041c0415101300062901e50404000400082f0105370115af04080715040a0e06211013090c04050e05010003030ad70403001c000b440108360100800200071e01e3040ad1020616040804261e0e010408150c050aaf020400000000030314cb040100220009060103030600030300800303060b003c0101000100
      (by decide) ⟨619, rfl⟩ (by decide +kernel)
  have cert300 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],1125,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert299 (.nil))
      31 191 0x30302000624011fc9040feb05000524010fe4040304000e4701008002000668011db1040ee105000523010ed804030005000d31011bff02000531011bfe040e890500063101ff040403000c5401084e01085a011a810200055a011a80040d830500055a010d800200065a01030319a7040e08280907050a041c0402020305040510051700053701d304030004000508010714018001000c06010303060003030000188902000003031888040c8702010003030c8404041d00390101000100
      (by decide) ⟨562, rfl⟩ (by decide +kernel)
  have cert301 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],1023,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert300 (.nil))
      31 164 0x1228012fa50417dd050005280117d202000928010b220100800200063f012afd0415c1050005270115be0200063f010e6f0127c10200056f0127c00413e3050005180113e0040400050009200124d10412ab050005200112a802000820010834010000030323e50411f5090005370111f20403000500120e01800100060601030306000303000020990200000303209804108f0201000303108c04041d00390101000100
      (by decide) ⟨511, rfl⟩ (by decide +kernel)
  have cert302 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩,⟨31,1,true⟩],913,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert301 (.nil))
      33 150 0x303000001acd107000501990101acd00456b10600057d0156a80404000500130e01163b0100800200063d014edf040b09060106111517041d03110c050100030327af0403001a000c55010e4101051801000003033bfb041e870900051b011dfd04030400051b010036f9020000030336f8041bbd02010003031bbc04040000030300801c000a0601030303030605003e0101000100
      (by decide) ⟨456, rfl⟩ (by decide +kernel)
  have cert303 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,1,true⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert295 (.cons cert292 (.cons cert290 (.cons cert288 (.cons cert287 (.nil))))))
      24 92 0x1ebdfb0db82b7010599c610cc030300890303051400071001008002000c0e010d2001800100140a010604010600030300000600050f01cd04010300052101bd020000030303bc04020a0015010105040103030503000e0101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have cert304 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨29,2,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      26 235 0x30303030000049a80e0c38b08ab92e0a2d90224aca626cd07c603030089000004a7d3b29301089e84df01cff12d000522018eeeb7a701078afb9301c5bd0c00057901df99bbbd010697978101c0ea0303008909f483a2f1010581f3a201b8b91d00052201f082bba30103ffac8c01add8030300890be4a086cd0103bca49b01a4cf1d000655010c9a8de3d50102d090df019abd0303008904ead0d9c90102b4c0bb0196881e0005310182fba7c7010295a1d00193ff030300890eceba99910101f3ede2018ea20303008908eed0fee70102cde80f9e0303008903030533002c0101000303000000000700
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have cert306 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,true⟩,⟨79,1,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      22 174 0x39d0200060f019c040203000545018f0100053801038e040408071d0601292301071f120c0503120010018d01028b021a0f4c1b1a011713170402010c10000e018b01028702000c018b01230e01102f01c90213104b210346300c0b020c00052f01000001c7020500053001c60402030008300108320101b702081f4a13191b0f1624010a0502100006100100000000030301b5040100000c000604010080030306000303060900260101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
  have cert307 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,true⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      22 180 0x30308b401a4008233b082e2b50115cdb68503f08d15000e210102f6019a00821194be9e8d01119ee1e503ced413000f3301f8018f03000f3301d8018b00821ddfc3c885010ccddbf40397d80303008916000b1201c1018903000f1201ae01860300085301064f0101a0018400820600070401050e01030302000604010600030300800000030300000000018b0211000512018a040203000c1d01030301840181008203030303050003030511001c0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
  have cert308 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,true⟩,⟨73,1,true⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      24 144 0x50f01f104010000000002e9090005080102e802001a018d0124018f0101fd020b2512390c210c240c0c0c0604010101100501fb0203000000001d00050d01f90401000001eb0700061f01ea0402000001e10231081704253221190805020000000001df190005080101de040200050017100100800200120e01060a0100800303030306000303060b002a0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
  have cert309 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,true⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert308 (.nil))
      15 97 0x303059af3fa9fae9d014ee407dd03030089000003150006640100000200151e0100800200150e010e3201061001c904010300061a0100000000030305a10402d1020100030302d004030000030300800303030306000303062300180101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
  have cert310 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,true⟩,⟨67,1,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      23 132 0x51c01cb0100061c01051f01c704010004000b01860102b30203000501a20102b1020005080102b00200135701094701230e01071b01081d0101ed020300053c01ec04020000050006040100800200060401060100051c010516010001e50211026113430c0c2a06010a050200000303008000000000030301e304012100230101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
  have cert311 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,true⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert310 (.nil))
      20 182 0x30311fcaf85a3dcad0162e709960e0007120199968cd3c70133dc904b8a030300890010000514010001001273010028cd03000501a20128cc04020400082e011ca9040e9f0500052e010e9404030005000e3e01050c01059904010400067401030304ff0402cb020100030302bf040300110007100100800200200e01060a0100800303030306000303060002eb021e2730140301042c16030a0502e702030000000002e5020000030302e404022e00210101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
  have cert312 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,true⟩,⟨47,2,true⟩],609,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      35 113 0x79102030005120190040203000e7401078304010000010600810a00053201eb04010004000c14010530010c060108240100800200070a01b70401000400061801a501000e2a01081201068d0200081201061801030305f704010000030300800303060003030303061500420101000100
      (by decide) ⟨304, rfl⟩ (by decide +kernel)
  have cert313 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,true⟩,⟨47,2,true⟩],491,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert312 (.nil))
      34 96 0xc27010ae502000508010ae404020400073b0113590106170109c90401000008f1020900050a01f0040200040005240108d702000624011d2601ed04010004000b0801008002000a060103030303060000000303079d04010e00410101000100
      (by decide) ⟨245, rfl⟩ (by decide +kernel)
  have cert314 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,true⟩,⟨47,2,true⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert313 (.nil))
      30 138 0xa21011bb702000521011bb6040ddf05000521010ddb04040005000b2701168702000543011686040b8f02010003030b8304040e000a1a01081c010000030311a70401000003030c00103a010eb902000508010eb804020005000d21010ddd02000508010ddc04020005000c08018003030600030300000bc902000003030bc804021400390101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)
  have cert315 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,true⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert311 (.cons cert309 (.cons cert307 (.cons cert306 (.nil)))))
      26 147 0x303018ec10381008209000606010a250111e002980082030305002da5bb92c5013eb0fda705b9f417000e280101ad90dd0174ff08950303008927a7a1decd0123ffc3db04c3fa030300891e00060401050003030303198d01ad008200001b8191eb83930126d1f43ad2030300891e00050401251e0100800200120e01060a0100800303030306000303060b002e0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have cert316 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩],1501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      35 105 0xb0182010e1f01b9040100000dab0700063d01aa0402000400052201008000000400052b01a30100083d01080e01123b010d8102000508010d8004020400061201062c0103030ced04010007000514010c060106080100800303060003030303060b00420101000100
      (by decide) ⟨750, rfl⟩ (by decide +kernel)
  have cert317 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩],1383,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert316 (.nil))
      34 104 0x50601083701db0100063701da0402000400085a01134001051301b1040103000824010ea90200061101a8010006110100000e9f04000508010e9e04020005000c06010f1b010df302000508010df204020000030303030600030300800303061300400101000100
      (by decide) ⟨691, rfl⟩ (by decide +kernel)
  have cert318 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩],1251,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert317 (.nil))
      32 129 0xa4901084301051f01a304010004000f7b01010600811181060005080111800200062701074801ef040103000d19010010df0300061d01de04020004000508010c330110b1020300051201b0040203000612010080000300051e0110a10401000500090601030306000303008003030600000003030fa9040114003d0101000100
      (by decide) ⟨625, rfl⟩ (by decide +kernel)
  have cert319 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩],1125,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert318 (.nil))
      33 180 0x30316b5040b9f09000520010b9a020014200115a5040ad70500062001d20100082001080186010000030314c5040aa70900052d010aa2040304000c52010c4c0113bb0200061b01ba0409e1020100030309dd04040d000652011389020005410113880409c70203070e340c100f10140305090c0509c102050019000508010714018001000c06010303060300061101ad0100061101ac040200050901000012830200000303128204020d003d0101000100
      (by decide) ⟨562, rfl⟩ (by decide +kernel)
  have cert320 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩],1023,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert319 (.nil))
      31 174 0xe31011dab040e0a1b031a052c040c04180404010e05010003030ed519000c24010c63011bcf040df10500062701e701000643010e73011a9302000573011a92040d9d0500051c010d89040400050005440100800200072001ed040cbd0400062001b601000820010834010000030318bb040c9f09000537010c9d0403000500120e01800100060601030306000303000016dd020000030316dc040bb302010003030bae04041d00390101000100
      (by decide) ⟨511, rfl⟩ (by decide +kernel)
  have cert321 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩],913,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert320 (.nil))
      33 133 0x180e01162f0127810200052f0127800413c70500052f0113c004040005000c6a01085601051b0122d7020005330122d60411ad050005180111ab040404000618010000030321e10410f10900061b01f004030300051b0100208f0200000303208e04108f0201000303108704040000030300801c000a0601030303030605003e0101000100
      (by decide) ⟨456, rfl⟩ (by decide +kernel)
  have cert322 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,true⟩,⟨43,1,true⟩],827,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert321 (.nil))
      24 112 0x303008004000c5101000003030293a9040189d70b000552010189d404030500175101253b0152eb0200053b0152ea0429b70500053b0129b50200083b01140a010604010600030300003b9902000003033b98041dd102010003031dcc040400000303008003030624002c0101000100
      (by decide) ⟨413, rfl⟩ (by decide +kernel)
  have cert323 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,true⟩],41,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert315 (.cons cert314 (.cons cert322 (.nil))))
      21 178 0x801e5012bef16a1008203030edeb816c4008200001100077301070a01090183010d3701038edf0401c7b3070005570101c7af0403050012018901779e05df008200000303060b00092201019def040f0c4e061f1010094f190a05010003034ef71600061801065301558b042ac905000529012ac504030000030300800a0006060103030600030300002581020000030325800412c3020100030312c004041d001901010504010303050300080101000100
      (by decide) ⟨20, rfl⟩ (by decide +kernel)
  have cert324 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨23,1,false⟩],25,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert323 (.nil))
      36 447 0xa0101090c0190018903000803e50101af019300030301e3019703030280019900030302a8019d030302e2019f00030303b801a5002600051701f301b200000303049801c0000303049201cc1200051501d101e4030303de01ef00030303d601fc0000030303a7028903030394028d0000030302a5029c0000003900830303000070dd9a8f9b25c9de85890237f8e336b90aa44200066b010698a1f8a3010a86d9fa0285920d0006130106e19f8af70106fac9bf01e9890d0006018b01048ea8bf8f0105a1e3fd01dadc0d00051101dfeaebab0104eab3b701d4bc0c00053601b9a2cddd0104de9818c30a00055801bffeefaa850102d9dc9f01d1c40d000801b20105ea8dcd830103e8e8d201c9b60d00052201fee9e4bf0103b1f2ba01c4c10c00056801808d90b50102f3a2cc01bde20c00052401f7e181ad0103afdb12ba0a0008570103aba58ae90102b48cf901b292030300890482e4948b0102a2e9c401b0b30303008907a0f5d587010292e8b501ad890303008906e2cef4810102849cd201abbd0303008905efb4bc8d0101fcfe0feb030300890303050002cc85d6930101c0d3d3019eee030300896800360101080a0103030200070101000100
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
  have cert379 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨379,1,true⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      34 131 0x403000005e3020700051a01e2010006730105018301056d01010600810400051801b104010300052201030602000d120105890200091201081a01fd0401000400083501091201051501d50401000400051b010403060004c50600062301c4040200051b010c0801030300800303060004a7020000030304a604021300410101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)
  have cert380 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      29 203 0x30306ce049500820403050b000a4301d9bffa9bc70192c5b3e2ed0206cfcfdf04c7801300096a010621019183e3bad37ccf8cadf1020693b4aa04be1100087601082701c6edffcebf42a4d59a950205e7d5a904b692120007280107060107550196ceebf1bd01d5f5b0c8bf0205b5edc904aab51300082d01040100050c01048103e30400062701030301c5d79087c341f2b082c1020580c0a1049fb1030300890000030303eb03dc008203030500040301adbf94a5a70104f08a92049bed030400893b00370101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)
  have cert381 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert380 (.cons cert379 (.nil)))
      35 185 0x403018dcdd69ff32f99f28ad1020acffe850590cb15000860010639013496c6e8f1018cf5e18efb0209b9daaa04febe1300053f01060c01056a0105000403000712010ac004b6008204030509000721010303399eeb8495019c80ae9c870207d9dee904deaf03030089190006440105000403030300800403060b000734010403000006bb0600061d01ba0403a30201000303039d04040000030304030600068b1700050801068a0402000003030303060b00420101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)
  have cert382 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨277,1,true⟩],603,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      35 146 0x30307830600076f010006f70300061501f60100087901053b01eb0100063b01ea01000d3b01d3040100040007140104030303060500064a010506010629010403060006a3020700050e01a204020000010600810000030306910f00082d010403060003030303060005fb020d00051201fa040203000c1201030305e504010000030300800303060f00420101000100
      (by decide) ⟨301, rfl⟩ (by decide +kernel)
  have cert383 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨277,1,true⟩],489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert382 (.nil))
      33 159 0x5019601073e010aab02000003030aaa042d0910181701120824093d0308010e0501000303059504040000032500177a01061c01099b0404d1020100030304cd04030e0006320100800200072001c90404ad022c0611090b050c242004531404010e0504a3020400000000030308b104010000032600091a010401000f2201040302000e0801008003030005060104030600030303030609003e0101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)
  have cert384 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨277,1,true⟩],397,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert383 (.nil))
      30 208 0x81e01209904100400066701108c04030400056701051e0106220118d9040caf05000522010cac02000e22010080000000000303149f040a910d000527010a8f04030000030700070601084c0110970200052901109604088f0500052901088b020006290104030603000c4601000dd30300062301d20406ed0400062301e901000c2301040300000d810600052b010d800406c70500052b0106c00404000500050801030306000303008004030600010600810b8702000003030b860405c5020100030305c304042500390101000100
      (by decide) ⟨198, rfl⟩ (by decide +kernel)
  have cert385 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨241,1,true⟩],771,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      33 101 0xc50010080000300052401089b0200082401060c010d6401081201e10100081201093401d90100113401092601010600810400051001b10100061001030100051e010303079d04010000030300800303060004030303060003030403061b003e0101000100
      (by decide) ⟨385, rfl⟩ (by decide +kernel)
  have cert386 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨241,1,true⟩],663,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert385 (.nil))
      32 154 0x53301cf0100063301ce0405ab022407092c0402101e120520290c0505a5020517000c6101062e0100000a8b04000508010a8a0200081501051b01d10100061b01d00100085401030100095401098f0200050801098e04020005000e1a01ff040103000a270103030303008000000800050d01e30401000008d7070005080108d6040200000303008004030600040303030613003c0101000100
      (by decide) ⟨331, rfl⟩ (by decide +kernel)
  have cert387 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨241,1,true⟩],571,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert386 (.nil))
      32 180 0x3030303000d019e011401960103030603000a1801cb0406ed0400061801e50100061801060182010d9b0406d50500064601cd0403000400055201040306000400052a01ef0423080313050217140f0606017f0c040110051400051b01b704030000040300000ca102000003030ca00406931500053c0106900404000500091a0106080100800303000906010303040306000403030300800000000003030b810405c5020100030305c0040320003b0101000100
      (by decide) ⟨285, rfl⟩ (by decide +kernel)
  have cert388 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨241,1,true⟩],463,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert387 (.nil))
      30 212 0x40300007a0500064b017ad2043dad05000528013da9040404000628010d01ba01070194012dfd041789050005610116fe040300050006019a01073e0123d30200053e0123d20457082717191107090a110c0810010e050100030311e904041b000c6401085c010303060300051b0119910200051b011990040cc90500051b010cc8040400000303000014ef020000030314ee040ad116000518010ab704040000040300000000030313e50409fd020100030309f204030000030303210005080100800403060003030403060b00380101000100
      (by decide) ⟨231, rfl⟩ (by decide +kernel)
  have cert389 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert381 (.cons cert384 (.nil)))
      25 199 0x3030194d906cb0700092701ecf206ab0400080d0101d4a7068f0082040800050d0104f5e605f50500080d0102839e05ed05000a019a01065c0101d1bb0468e3060005210168dd0403000500072901040300003fad02000003033fac041fd902010003031fd604040000030300800403062200055601060100170101062a0103fdca05ca00820403050004037db2d2ae810193bbe3cbab020ac6e0cd05b2c203030089000000000303779c05a72e00060e01030303033ecb04fc00820303050d00280101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)
  have cert390 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨211,1,true⟩],1089,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      36 145 0x94b01ef0100062901ee0100083601066a0104030603000b5601052201c10100060d01c0040200000ab90700061501b8040203000a5f010a9902000619019804020004000d27010a8302000508010a820402000500060e010506010303060300052301040306000106008109e1020b00050a01e0040200000000030309d304010000030300800303061600440101000100
      (by decide) ⟨544, rfl⟩ (by decide +kernel)
  have cert391 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨211,1,true⟩],969,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert390 (.nil))
      34 127 0x301000a4701052d01040100052d01071701bf040100000cb1020800050a01b004020004000524010c93020006570100800200092201091601040306000400051901dd0401000400061f010713010bb9020300051a01b804020300081a0104010005140101060081000003030b970401000003030303061300400101000100
      (by decide) ⟨484, rfl⟩ (by decide +kernel)
  have cert392 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨211,1,true⟩],855,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert391 (.nil))
      33 167 0xc01ac0110cf020005540110ce04311c320c01092e10190619110c050100030308a71700064901030100074b01000003030fe70407f50900062b01f30403000400066001064401094c010ed90200062301d80407ad020100030307ac04040d00061901072d01000ea703000508010ea60402000500060e01051c01030100070e01060601040306000303008003030600040300000d8302000003030d8204021b003d0101000100
      (by decide) ⟨427, rfl⟩ (by decide +kernel)
  have cert393 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨211,1,true⟩],741,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert392 (.nil))
      31 187 0x3030080040008018b0119e30200051b0119e2040cf90500061b01f1040400040005700118f5020005700118f4040cbd05000570010cba02000870010401000841010a01820107620115bb041e0b171110032c1c0418080b2d190e05010003030add04031b000c3501064f0106290104010007230112d1020300052001d00409a90400062001a8040403000a20010303000000000303129f0409930201000303098f040300000303008003030600040303030625003a0101000100
      (by decide) ⟨370, rfl⟩ (by decide +kernel)
  have cert394 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩,⟨211,1,true⟩],643,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert393 (.nil))
      31 210 0x4010007060106018301064c010401000b4c013ffb042517054314071d0b053e02090f00064c011ffd040300050005290134b5020005540134b4041a9f05000554011a9a020008540104030600030500065401076f0129cf040427181507100117031d28010c050100030314e70403190009230105440122e9020005290122e80411bd050005290111b4020007290180010006060103030600040300001cf102000003031cf0040ec514000518010eb80404000003070005140103031bdf040df102010003030def04031000390101000100
      (by decide) ⟨321, rfl⟩ (by decide +kernel)
  have cert395 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,2,true⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert389 (.cons cert388 (.cons cert394 (.nil))))
      23 265 0x30304b5c10ca20082030a000501b7014e87b1f48d3f9cfe95af020790d0f406b7ba12000901b7010515010fe7890407f3d30700054f0107f3c403000801d30104030600038dcf0700052d01038dce045503210413120e0818080909090c091910050100030301c6e70404000004030000019ba1022900050185019ba0044dd50500050185014dd00404000003030409001301870106360102f4bf08ae05000836010288d7088205000836013d90cca8ff69fa8083d502099cef9805ffd0030300891600062201058da507c90082030305000303058ff507990082040305000403030300000000030301dcd1046ebf02010003036ea804030000030300800303063a002a0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
  have cert396 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,2,true⟩,⟨17,1,false⟩],19,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert395 (.nil))
      25 185 0x2ab010085018bf08a9dbb64b3a2a1a90208acbaf3019ce10fb2030300890303040048f98486dd010afca5079f8a0304008900000335000714010804010303008004030303030304030ec79a3fc90082000000001700207901040301dbd82bee0700081a0102c4e11bd20082040800060d0198d814c70400080d0103b19b13800082030800050d01048a800e84008204030500030368d3d5c8db46fcefa6c90206c1aac806c4940303008923001f0101050401030304000400
      (by decide) ⟨9, rfl⟩ (by decide +kernel)
  have cert397 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,4,true⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      13 494 0x3dbe3c3c880a3019ecbebedaae16d8badd7dcc2cb03059601b06e0303008906d6c0ecdb930ac084daafb10be39ba9cbbb0343f68d38c00a9e030300893d000803b90148bb958780e1f31893dcad80a0d1018bb0f3c5fdfb9b0303bb0199671c0005038f01e4d585f1f4d104a8bf86afe49b04bf8d86c4b4890301959107ed02ea1c00061a0102e1b485df9b03f9da99ba8902328ce733c309f5140006018a0122e29286c7198ebfaeed23b5dd93cf0310eaa6d302d1f30303008923b6a3be8519aac596d708b8ecb29d030db491e302be990303008913b8e0c58b1480d9c3d921dbe5eff3030bd3899302ad4c0005600111b2c0818113a9a482ab13fbc5adb90315c39b25fc030300890a98c0c8e1bd10bfed8a98bf0c86bae78495030aa1849e02a8cd330007019d010f01d0015d84e5cd6dd9c4ef4bf4bde5035afd06bc02cb13000536018de9a4f7a3078fd6dfb1a10d9baef0ce8b0321b3fc2cb209ac1900063e010a85c1cfd908a28087f3020ca28ae802b0ae0303008905c7a3baf50bd88aeea702178fc725c7030300890196e7bdb3f7010ad495fe02a0bc38000618010de7879af10eb881b8fb0209b1a4c7029bd90303008916000c36010387c18dcd81dcf303b0a0c5dfaeb0d101908aeccaba909b0301855a4e030300890303030304000303042a000e0101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)
  have cert398 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,4,true⟩,⟨31,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      21 384 0x63abc78348babec166ebb7eb03158a02cc019f13000601bd010000019dc2c1c6c334c0eb97c102019ea4bd50c70caa160006018401188ec4839911efeb86b30fe5cdb2910326aaeaf703c0c30303008913cd85b3d51a9aaac6c712c98d9ced0320fe94c903aa8b030300890ff8ffbbd718fea8c99d1c808bcddf031ce394d503a08803030089128ef4c9fd0feffb9dff18fba794d5032ad3e23a860303008901ace6a9a4f301d6fcd3e1d1020fd4e18f038dfb7e000801c5010fe19bccc50f8bb2f4970583e6a6dd032cf58133bd15000838010bcfc0d9870ddae9f8ad0eb3f7d88f031094a1ab02e399030300890db5d8e5f50ea7c7a7a70ecdc1bd8d031dede02cdc03030089030305001a8ba8929f1caf8bbbb513a5adc3e7030c9ce49102cda80303008915a5cdeefb1ae2c2daa91ccc94a8e3030b9c95e202c3e50303008919c7e7a8b512adcc92e719e597bbcd030a8ade8b02bfa9030300890ba5cbcdd30dccedc9f1189aa2cdfb0308ef9ce302b2fa0303008901a400270101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)
  have cert399 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,4,true⟩,⟨29,1,false⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      25 525 0x3dd9a1933bf4b1f162d488fb031bc302fc0112000503eb0117dcd5ae80a707f49cba808d02069ea90ffe0499140006210103030000040005019301efada7fe814fe4b7ffab0201aebf8203fad1120008300102adbcd3b706f7aea4bd0220bca34c9e10000502d501cf82c0b7f302aecdf486d10209b1b69503cfde13000848010898e2f6af05e783abe5026e8ab844e6100008700105e1dc919701f5f485dd02289c8241cc0303008902b8b08bbddd01efaf96d39f020dc1b4e203ae95280008280101a788a7bf37d88d950228bcc53c8203030089629da2f491010eee9daf039bba200008410105dbe9f2d70886e8849d023081bf359c100008019d010896f895f702dcfdb1fd02228efe2fe70303008968c0eef8ed010fdcf49e02ef9e2100063001000004ae95d7e707ccf6d0cd021ff5a92e9f1200052e01cbd2dffd8b02d7e4c88bd9020f9af4d002e9951300062e010982fd8ae70380ff83cd0218fbcd2a8d1000052e01a491aecff502dd87b0c1a7020d88d9b102d8cf130006450105b2b3ebcf04efc8fdc50215cfdb27dd10000873010784a2f1ef05b5c3aaa50212f3a526d20303008901a384a58aa736ac8cae8d020ae3e09502ca932700062e0106bfc0baff08a884f1d5020fae9a23da0303008904cafb9d9cb101c3d3df89bb0209bdc28902bdae03030089000007fecfe9c708e7dfabed020cfd9521fe0303008903030545002e0101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)
  have cert400 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,4,true⟩,⟨23,1,true⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      28 494 0x49efec0dd01b4ffc09f023cc4d53be1100008019d0103fd9e86bd069f9eefbf0213abf835d7030300896da8d99a8f0108f5a0d0039caf2100082e013996cf8d02cde7a6af0213d79033f60f00057501d3d5f1dd9946c7a5f4b30209b0c2fa0395c61200082e013cb7e98d0589d290af0213e3d22fa3030300892781bba5e702dbb69deccd020aad949d0382fb260008480104f097e88506c5c7bad7021ba1dc2cce10000901a801d4caf4e504aca3b2f70212d1fb2bb10f000501fc018ca5d799cd01e4dda0d5ef020ad0dfab02f2dc130008300103b0cdc99503caf9cf87021287ff288c10000501fa01aff18cc7fb02aa81c6ada9020b92f7c302e4ae13000801f40105a1cad7ad049ba3a98f0210aec22694100008180106aff2cfc5028ffbc597020d87b223cb10000818010795a3f5b507a7a0e9e7020ac7ac20d31000083d0105cc998ffd04a9bdbbff0209c69c1fae0303008964b0b6f1d10107c4b4d402bb962100065b0129e2dac50df69e970208eba41ee00e0008180104b8ecd79d03f8aed3df020885861dcd03030089030305005e8fecad0594efbc8f0207bcc41d87030300890199f5f88aa904d0a3f3a8e30206aec5fd02afb13f000628010284839e950391b69687020697f31c83030300890291e8a9a8c50105bb8cd802a9fc030300892600350101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
  have cert401 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,4,true⟩,⟨19,1,true⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      34 652 0xce69791fd10c7e6c1ff0bd5bc9ed503098fb98002dae217000501ff019fe3d2e107f2e5f9cb0ef6d68f99030ad9b921ea140008730110ddfec1b311efdea79112a0a8f3db030891a99502d0f31700051901eab6aea90d9ec6a0e304b4ece0a10305f4a91ffc03030089028fdf8984f50ba381e9f4a703e180cdfc8d03058486fb02cde632000858010ebfb09bf10afdaa91fb03d4b8dba90307bece1eeb15000801a6011181b18fd111fbc4c19b12a4a0a7890305b5b31b14000556010fcab29ed7af0babd5bdc7e509f6e19d97f70305affdcd02b59e1a000803ab01119887ec9b05ddada4890e9a98c8830305a4db8202b016000502b4010b86f8ed810ffdb1e0ab05a9e5f5b90304d3ee19b80303008905e3edd892890491b3a1ea830204fde1e002a9de2d000650010c989dc299048889ebb301adadf99103049bff198915000602850105000bb6d5ffd909fab6ddf30fcec6b0d10303cfdc17b117000501a1018cc3c7becd06eaf5c6ccef02049be6a0029dbf13000601b3010898eb95d708f0bde59d0fa0c8dddf030480a5c3029bcd03030089099692efc50fad8fe1970ba1f4d3dd0303daca830296900303008911d4c5ddfb1297a0dba90c9acfd1e30303be94c50290fb030300890a87ccdbc70fd2f8afed0baec298cf0303a4afbb028dd6030300890dc695c2b510e7e5fce711f380e5cd03038898a10288fa0303008906db99dce908b1a2d2a302e5e0f0e103028c8613bc03030089159defe6eb0102f6edbb0284bd01ad0006360104d98ec8ad07db9ef68f0eeee98e850302dfa6f602838403030089030302d1b09dceef70badf9aa50202c9bb8601fc943000062201030301c2f8d2929109e9cab1ecdb03a398e5f9c90302bfb6d401faed030300892000410101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
  have cert402 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨71,1,true⟩],1249,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      35 133 0x1f9702000508011f9604020005000f21011d8102000508011d8004020005000b60010a5201051501f1040103000a15011bc502000508011bc404020005000508010c2b01050d01c7040100001aa107000508011aa004020400071e010918010080030306000000030317f104010000030303030600030316f00eee00821e00410101000100
      (by decide) ⟨624, rfl⟩ (by decide +kernel)
  have cert403 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨71,1,true⟩],1105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert402 (.nil))
      36 122 0xc01830130c90200051d0130c802000601890103032f9704010007000730012abb02000508012aba02000c150127cd020005080127cc020011300109220123df0200050d0123de0402000022b9080005080122b8040300051f010080020010060103030303060020970200000303209604021100470101000100
      (by decide) ⟨552, rfl⟩ (by decide +kernel)
  have cert404 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,4,true⟩,⟨19,1,true⟩,⟨71,1,true⟩],985,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert403 (.nil))
      35 134 0x1b8b30300060f01b8010005700101a1a7020400050b01a1a604020005000525010181b903001175010916010851015ddd040104000e19014e9902000508014e9802000626010a3a0143b30200050d0143b2040200003bbb08000508013bba04020400061201061801030339a104010000030300800303060003030303061500420101000100
      (by decide) ⟨492, rfl⟩ (by decide +kernel)
  have cert405 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,4,true⟩,⟨19,2,true⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.nil)
      45 514 0x6a6e9f7af50969984e5023db8f24f0f000502d6016dd2d2e6fd24c69bccff0239ffef4ee3030300890785d6d8a102acc7c88b0236e79c4da5030300896e879da09724d7df8add0233f2dd4cca0303008963f8d2a2fb21a89bb6a9022cc59e4b9b03030089030363cfa380d9219ab6aaf30223cef245ed0303008945ceaf8ff3179a8fdad10221c8c144a7030300895badeed6c11eb9fa9ceb021eeebe43e80303008901f58cebdf4edafa80f5021cb4c541bf0303008951e2dec7ad1ba0f4ed8f021afb9e4101b1000502840165e2c2da876fffb6d0ad0218fd943fe70303008960cb8be9b9479dd491d30217bddb3ecf030300894ad1d99ebd3ff598cdff02168ffc3def030300891fb7c6e2d731c1e7e4dd0214d28f3ce4030300895fe6f5db896e80f2a6830213ddab3be00303008914abbb82bf54ed89b3950212bed73bb60303008962af9ae0f547e9d98ee70211abc339ec030300896ab9dfcacb71c795cb990210e7f639c6030300894edd96f7cf1a9f87d2c50210a78638fb030300894dacc9cc9d40e8e8dd9f020f9cc838d60303008956a2c2b8e943e5bbd6e3020dcaed37850303008913d4b88cd554d088b6c7020cd0a535c40303008943e7adf4b964d6afd993020ca5f93588030300891dafd592af09e59cb0e5020bfdb534ea030300890ba3b691932ae5e29ef1020bbda034b00303008902ac00570101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
  have cert406 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,4,true⟩,⟨19,1,false⟩],21,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert401 (.cons cert404 (.cons cert405 (.nil))))
      18 400 0x358cf6d33985ceb11381efbb031ed704cf021200051e012fef83d1b4a921abdaf7d2e31cbff884b2a10304c6f914910619000502e401054101aac6248b008216f8dca08355dc94bd81024a85b454df03030089569fb2feeb43e4b6c3b902419fb15196030300892e000d0101063601fda09e90db01a9e08a85c906fcd1879cc303289c8603a9e0030300891c0007520187ac12a100820600082b01051501c2a50401e1a5020100030301e192040300110009060103030600030300800303060b001701e301030302e8cb0cc4008203f49eba9ac904edd3f1dfc3059690aef6c10301edaaad0397f12300083b010196f9fcf10cd887bafb10c38bfaa90304e1812c8e030300890b9fb9f0f3df0bb7b3f0bbf50bbfb1f0a9a70302f7f09203888b3300084a0145f7cda90cbd86d5e30aa79ca5a10313e7bc29fe1400084b0107dbd4ede102c99ca4cb0d93bdc8990305ea9c27940303008960cab9e8b9010486edfa02f1b3030300890000000009ebbdf29109b6d9aedb0fb7fccbc9030ce3eb23f6030300890303054a001c0101000100
      (by decide) ⟨10, rfl⟩ (by decide +kernel)
  have cert407 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,4,true⟩],17,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert406 (.cons cert399 (.cons cert398 (.cons cert397 (.cons cert400 (.nil))))))
      25 559 0x3ac0ff833aeca6c13afadeab031cdb058402e413000501d601effea8a4a301aeadf2f3a10198bde18dcb0340e9d555cb12b403030089040304000403040000002ea193a30fb5dbe12cbdf08b032aaf049801ee030300891bfccaa6b4a51dd884b9c1b70207cec5148b0551000901a0010502ab010301af893de20082029cbfa2efdf01cb83abdff50201b5edbc03e3841c0008290105bfa5f6d501eab7a7c7020c96c843b20303008949e8e8c59b0104bca4e503ce822100120382014ff79bb8c4a2f362f5b5cde292d1458dfdb7b189db0308f801dd7e0303008901c5e4edd1c9df01bef8d9a9b7f502b9d6b1ffd1a70302cae00ac503a53c00065a01030300000ad4a8939703c6e2dbdd0197cbc99f0356a3ed3cf4190008018d0116a7f189bf07b7fb839502bda981870337a5d53a890303008905a789d9c09505e4a4a18c8701f6e1b5d9ad0312c9d3e302fceb33000835010df7afb5a71c80c8998d1581f4a1af032fed853591150005350199c6a4bca903fea3e7dee30211c9858e02eca213000801a50103aaeda2ff0ce5aba4d504a1e3e1c70325d0de2f14000535010303050013a980969f1de6b8b9b509f7bdbde7031dafb82aa90303008902f181c5aea502e4cdcb83b7020dc4eefa02c58f31000653011795cac79307dcc3c2b10ea0c884bb030bf5fac502bfdf03030089218fd8a8ed16dca4a6cf13a0bdd0c5030a9f84a902b18c030300890c8193e0c11baebefceb20bdcdb0f90309b3a3c402a8b00303008951002f0101000100
      (by decide) ⟨8, rfl⟩ (by decide +kernel)
  have cert408 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,3,false⟩],17,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert407 (.nil))
      21 366 0x3901008508c5ffc9a99301018b9a058001c66b13000702a7010e91d5128403d201cb09000602970132c7aba09b78dfa0ed89019091f2dc830301b7e5d3418208c7030300891ceab7ffe909ce92d5a337938fb8a1036bdef337f2089f030300891185ad87ad6dc9a1ba8f018cb59dcb85034284be2d9f074f000501f3017eaec9b587019281d5c9ad64cefb89cf0329869f26fc079518000552018aa8f1c4d52e8dd0c1c777a1ada2ed031d84b522c007800303008934db8edcef11c984f4a539e6e097f70314f7a31e8006cd030300893795f2c5937aa48df9b128e1afa8bb0310bd9c1bea06b103030089018f9ad3cee12fde9befcb43ede7ebd9030cdfd419ff06a4030300890bd3f0c1a503f1a5c0b76997f4a2bd0309a59617b4068c03030089109bdb93ff6da68693d5018ca9bf93c7030794a014f205ee0303008901a4001e010105140112d5a9bd01eab6149005de0b0006150100000018d2d3e28c17e7c06fa514d70303008900001500
      (by decide) ⟨8, rfl⟩ (by decide +kernel)
  have cert527 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨13,1,false⟩],17,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkCofactorPaletteBlock_closes (threeTailHeadPruning (10 ^ 21)) (.cons cert408 (.cons cert396 (.cons cert378 (.cons cert324 (.cons cert305 (.cons cert304 (.cons cert303 (.cons cert302 (.nil)))))))))
      22 103 0x9018e01070a01083001067801030301fd830402012310131b0405080f04110c05010003037ec1041b0005420100800303060003030609001601011035016cc1fde204b59b249903030089030300100007040104000303000006000701010301000f0101000100
      (by decide) ⟨8, rfl⟩ (by decide +kernel)
  exact box_closedBelow_iff_raw.mp cert527
end
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.main sub_H1 sub_H2
