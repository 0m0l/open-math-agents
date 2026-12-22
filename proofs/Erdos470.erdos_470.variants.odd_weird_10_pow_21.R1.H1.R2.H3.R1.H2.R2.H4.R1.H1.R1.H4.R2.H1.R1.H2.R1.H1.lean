import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1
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

/-! Shared rank-seven certificate helpers. -/

namespace FangRankSevenSharedAF064F3CEFE1B891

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

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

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
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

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
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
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
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem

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
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

theorem close_at_nondeficient_minimum {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hpoint : ¬ (number b.minimum).Abundant ∨ (number b.minimum).Pseudoperfect ∨
      ∃ d ∈ (number b.minimum).properDivisors, ¬ d.Deficient) :
    b.Closed := by
  intro xs ys ⟨hfit, _, _⟩ hvalid hw hprimitive
  have hdvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit) _
  have hmin : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  have hnd : ¬ (number b.minimum).Deficient :=
    fun h => (deficient_iff_divisorSum_lt hmin).mp h |>.not_ge hnondef
  obtain hlt | heq := lt_or_eq_of_le (Nat.le_of_dvd hw.1.pos hdvd)
  · exact hnd (hprimitive _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  · rw [heq] at hpoint
    rcases hpoint with h | h | ⟨d, hd, h⟩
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
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

theorem pseudoperfect_of_excess_list {n : ℕ} {ds : List ℕ}
    (hn : 0 < n) (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (hsum : ∑ d ∈ n.divisors, d = 2 * n + ds.sum) : n.Pseudoperfect := by
  have hds : ∑ d ∈ ds.toFinset, d = ds.sum := by
    clear hsum hdivs
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd, hnd⟩ := List.nodup_cons.mp hnodup
      have hd' : d ∉ ds.toFinset := by simpa using hd
      rw [List.toFinset_cons, sum_insert hd', List.sum_cons, ih hnd]
  have hsub : ds.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hdivs d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ ds.toFinset, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hsub
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

theorem close_minimum_eq_two {b : Box}
    (h : divisorSum b.minimum = 2 * number b.minimum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hp : ¬ (number b.minimum).Abundant := by
    rw [Nat.abundant_iff_sum_divisors, ← divisorSum_eq hv, h]
    exact lt_irrefl _
  exact close_at_nondeficient_minimum h.ge (Or.inl hp) xs ys hmatch hvalid hw hproper

theorem close_minimum_witness {b : Box} {ds : List ℕ}
    (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ number b.minimum ∧ d < number b.minimum)
    (hsum : divisorSum b.minimum = 2 * number b.minimum + ds.sum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hnondef : 2 * number b.minimum ≤ divisorSum b.minimum := by omega
  have h : (number b.minimum).Pseudoperfect := pseudoperfect_of_excess_list
    (number_pos hv.1) hnodup hdivs (divisorSum_eq hv ▸ hsum)
  exact close_at_nondeficient_minimum hnondef (Or.inr (Or.inl h)) xs ys hmatch hvalid hw hproper

theorem close_minimum_has_nondeficient_divisor {b : Box} {d : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hdvd : d ∣ number b.minimum) (hdlt : d < number b.minimum) (hd : ¬ d.Deficient) :
    b.Closed :=
  close_at_nondeficient_minimum hnondef (Or.inr (Or.inr
    ⟨d, Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩, hd⟩))

theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hfit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split hfit hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons hfit h)
      · exact Or.inr (.cons hfit h)

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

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
  have hprime (ls : Coordinates) :
      (∀ x ∈ ls, Nat.Prime x.1) ↔ ∀ p ∈ ls.map Prod.fst, Nat.Prime p := by simp
  have hordered (ls : Coordinates) :
      ls.Pairwise (fun x y => x.1 < y.1) ↔ (ls.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  rw [PrimeCoordinates, hprime, hordered, decrement_primes]
  exact ⟨(hprime xs).mp h.1, (hordered xs).mp h.2⟩

theorem decrement_dvd (xs : Coordinates) (i : ℕ) :
    number (decrement xs i) ∣ number xs := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero =>
      simp only [decrement, number_cons]
      exact Nat.mul_dvd_mul (pow_dvd_pow p (Nat.sub_le e 1)) dvd_rfl
    | succ i =>
      exact Nat.mul_dvd_mul dvd_rfl (ih i)

theorem close_minimum_decrement {b : Box} {i : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hlt : number (decrement b.minimum i) < number b.minimum)
    (hdec : 2 * number (decrement b.minimum i) ≤ divisorSum (decrement b.minimum i)) :
    b.Closed := by
  intro xs ys hfit hvalid hw hprim
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit.1 (primeCoordinates_left hvalid)
  have hd : ¬ (number (decrement b.minimum i)).Deficient :=
    fun h => (deficient_iff_divisorSum_lt (decrement_coordinates hv i)).mp h |>.not_ge hdec
  exact close_minimum_has_nondeficient_divisor hnondef (decrement_dvd b.minimum i)
    hlt hd xs ys hfit hvalid hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def witnessOk (n s : ℕ) (ds : List ℕ) : Bool :=
  ds.all (fun d => decide (d ∣ n ∧ d < n)) && tightlySorted ds && decide (s = 2 * n + ds.sum)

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
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumOk witness b = true) : b.Closed := by
  simp only [minimumOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact close_minimum_with_tail h hnondef
  · exact close_minimum_eq_two h
  · obtain ⟨i, _, hi⟩ := h
    simp only [decrementOk, decide_eq_true_eq] at hi
    exact close_minimum_decrement hnondef hi.1 hi.2
  · exact witnessOk_closes h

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

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

theorem closeBelow_split_slot {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hlt hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim

theorem closeBelow_split_next {ss : List Slot} {B p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedBelow B)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hlt hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hlt hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hlt hw hprim
    · have hqmin : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hqmin, hqlo, hq, hqodd, he, ht⟩, hlen⟩
        hcoord hlt hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem number_ge_floor_product {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2) : ps.prod ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (fun x hx => (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hle, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have hpq : p ≤ q ^ e := hle.trans (by
        simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e by omega))
      exact Nat.mul_le_mul hpq
        (ih ht (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)))

theorem one_le_limitingIndex {p : ℕ} (hp : 1 < p) : 1 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  unfold limitingIndex
  rw [le_div_iff₀ (sub_pos.mpr hp')]
  linarith

theorem floorIndex_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p) :
    1 ≤ (ps.map limitingIndex).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_limitingIndex (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

theorem floorIndex_upper {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : xs.length ≤ ps.length)
    (hp : ∀ p ∈ ps, 1 < p) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ps.map limitingIndex).prod := by
  induction ps generalizing xs with
  | nil =>
    have hn : xs = [] := by simpa using hlen
    simp [hn]
  | cons p ps ih =>
    cases xs with
    | nil => exact floorIndex_ge_one hp
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, ht⟩ := hr
      have hp' := hp p (by simp)
      have hq : 1 < q := hp'.trans_le hpq
      exact mul_le_mul ((index_le_limitingIndex hq).trans (limitingIndex_antitone hp' hpq))
        (ih ht (by simpa using hlen) (fun r hr => hp r (by simp [hr])))
        (coordinate_prod_nonneg _) (limitingIndex_nonneg hp')

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem squarefreeExcess {m q s : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m) :
    (∑ d ∈ (m * q).divisors, d) + (2 * m - s) * q = 2 * (m * q) + s := by
  have hc : m.Coprime q := (hq.coprime_iff_not_dvd.mpr hfresh).symm
  have hqsum : (∑ d ∈ q.divisors, d) = 1 + q := by
    rw [hq.divisors]
    simp [hq.ne_one.symm]
  have hadd := congrArg (· * q) (Nat.sub_add_cancel hdef)
  rw [Nat.add_mul, Nat.mul_assoc] at hadd
  rw [hc.sum_divisors_mul, hs, hqsum, Nat.mul_add, Nat.mul_one]
  omega

theorem squarefreePseudoperfectOfSubset {m q s h : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) {t : Finset ℕ} (ht : t ⊆ m.divisors)
    (htsum : (∑ d ∈ t, d) + (2 * m - s + h) * q = s) :
    (m * q).Pseudoperfect := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hm => hfresh (hm ▸ dvd_zero q))
  have hmq : 0 < m * q := Nat.mul_pos hm hq.pos
  have hltmq : m < m * q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
  have heq := squarefreeExcess hq hfresh hs hdef
  rw [Nat.add_mul] at htsum
  have hbase : t ⊆ (m * q).properDivisors := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp (ht hd)).1
    exact Nat.mem_properDivisors.mpr
      ⟨hdvd.trans (dvd_mul_right m q),
        (Nat.le_of_dvd hm hdvd).trans_lt hltmq⟩
  suffices hex : ∃ u ⊆ (m * q).properDivisors, ∑ d ∈ u, d = (∑ d ∈ t, d) + h * q by
    obtain ⟨u, hu, hus⟩ := hex
    refine ⟨hmq, (m * q).properDivisors \ u, Finset.sdiff_subset, ?_⟩
    have hc := Finset.sum_sdiff (f := fun d : ℕ => d) hu
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at heq
    omega
  rcases hh with rfl | hh
  · exact ⟨t, hbase, by simp⟩
  · obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hh
    have hmem : h * q ∈ (m * q).properDivisors := Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hdiv q, Nat.mul_lt_mul_of_pos_right hlt hq.pos⟩
    have hnot : h * q ∉ t := fun htq =>
      hfresh ((dvd_mul_left q h).trans (Nat.mem_divisors.mp (ht htq)).1)
    refine ⟨insert (h * q) t, Finset.insert_subset hmem hbase, ?_⟩
    rw [Finset.sum_insert hnot, Nat.add_comm]

theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (hlo : a + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := hcover (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq hfresh hs hdef hh ht (by omega)

theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

theorem squarefreePseudoperfectOfProperInterval {m q s h a b c : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  refine squarefreePseudoperfectOfInterval hq hfresh hs hdef hh ?_ hlo hhi
  intro x hx hy
  have hm : m ≠ 0 := fun hm => hfresh (hm ▸ dvd_zero q)
  obtain ⟨t, ht, hsum⟩ := hcover (x - c) (by omega) (by omega)
  have hbase : t ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (ht hd)).1, hm⟩
  rcases hc with hz | he
  · subst c
    exact ⟨t, hbase, by simpa using hsum⟩
  · subst c
    have hnot : m ∉ t := fun h => (lt_irrefl m) (Nat.mem_properDivisors.mp (ht h)).2
    refine ⟨insert m t, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_rfl, hm⟩) hbase, ?_⟩
    rw [Finset.sum_insert hnot, hsum]
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem close_squarefree_interval
    {ss : List Slot} {q next : ℕ} {m s h a b c : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q)
    (hnd : (2 * m - s) * q ≤ s) :
    (⟨ss ++ [⟨q, 1, false⟩], next, 0⟩ : Box).Closed := by
  let box : Box := ⟨ss ++ [⟨q, 1, false⟩], next, 0⟩
  intro xs ys hmatch hvalid hw hprim
  have hminimum : PrimeCoordinates box.minimum :=
    minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hcoords : box.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [box, Box.minimum, Slot.minimum]
  rw [hcoords] at hminimum
  have hq : q.Prime := hminimum.1 (q, 1) (by simp)
  have hqcop : q.Coprime m := by
    rw [← hm]
    apply Nat.coprime_list_prod_right_iff.mpr
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    have hyq := (List.pairwise_append.mp hminimum.2).2.2 y hy (q, 1) (by simp)
    rw [← pow_one q]
    exact Nat.coprime_pow_primes _ _ hq (hminimum.1 y (List.mem_append_left _ hy)) (Ne.symm hyq.ne)
  have hsum : ∑ d ∈ m.divisors, d = s := by
    rw [← hm, ← divisorSum_eq (primeCoordinates_left hminimum), hs]
  have hnot : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp hqcop
  have hpp : (m * q).Pseudoperfect := squarefreePseudoperfectOfProperInterval hq hnot
    hsum hdef (hh.imp_right Nat.mem_properDivisors.mpr) hc hcover hlo hhi
  have hn : number box.minimum = m * q := by
    rw [hcoords, number_append, hm]
    simp [number]
  have hd : 2 * number box.minimum ≤ divisorSum box.minimum := by
    rw [divisorSum_eq (hcoords.symm ▸ hminimum), hn]
    have he := squarefreeExcess hq hnot hsum hdef
    omega
  exact close_at_nondeficient_minimum hd (Or.inr (Or.inl (hn.symm ▸ hpp)))
    xs ys hmatch hvalid hw hprim

theorem close_nondeficient_squarefree_prefix {ss : List Slot} {q next r : ℕ}
    (hr : 0 < r)
    (hnondef : 2 * number (ss.map Slot.minimum) * q ≤
      divisorSum (ss.map Slot.minimum) * (1 + q)) :
    (⟨ss ++ [⟨q, 1, false⟩], next, r⟩ : Box).Closed := by
  apply close_minimum_with_tail (b := ⟨ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)], next, r⟩) hr
  change 2 * number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum) ≤
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
  rw [List.map_append, number_append, divisorSum_append, ← Nat.mul_assoc]
  simpa [Slot.minimum, number, divisorSum, powerSum] using hnondef

def HeadRangeClosed (ss : List Slot) (r lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → q.Prime → Odd q →
    (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed

theorem headRange_join {ss : List Slot} {r lo mid hi : ℕ}
    (h₁ : HeadRangeClosed ss r lo mid) (h₂ : HeadRangeClosed ss r mid hi) :
    HeadRangeClosed ss r lo hi := by
  intro q hqlo hqhi hp ho
  by_cases h : q < mid
  · exact h₁ q hqlo h hp ho
  · exact h₂ q (Nat.le_of_not_gt h) hqhi hp ho

theorem headRange_single {ss : List Slot} {r q : ℕ}
    (h : q.Prime → Odd q → (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    HeadRangeClosed ss r q (q + 1) := by
  intro p hlo hhi hp ho
  have e : p = q := by omega
  subst p
  exact h hp ho

theorem headRange_squarefree {ss : List Slot} {m s h a b c lo hi : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlow : s ≤ b + c + (2 * m - s + h) * lo)
    (hhigh : a + c + (2 * m - s + h) * (hi - 1) ≤ s) :
    HeadRangeClosed ss 0 lo hi := by
  intro q hqlo hqhi _ _
  have hu : q ≤ hi - 1 := by omega
  have ha := Nat.mul_le_mul_left (2 * m - s + h) hu
  have hb := Nat.mul_le_mul_left (2 * m - s + h) hqlo
  have hc' := Nat.mul_le_mul_right q (show 2 * m - s ≤ 2 * m - s + h by omega)
  exact close_squarefree_interval hm hs hdef hh hc hcover (by omega) (by omega) (by omega)

theorem decrement_append_left {xs ys : Coordinates} {i : ℕ} (hi : i < xs.length) :
    decrement (xs ++ ys) i = decrement xs i ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simp [decrement, ih hi']

theorem product_after_head (ss : List Slot) (q : ℕ) :
    number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = number (ss.map Slot.minimum) * q := by
  rw [List.map_append, number_append]
  simp [number, Slot.minimum]

theorem headRange_decrement_nondeficient {ss : List Slot} {r lo hi i z t : ℕ}
    (hi' : i < ss.length)
    (hz : number (decrement (ss.map Slot.minimum) i) = z)
    (ht : divisorSum (decrement (ss.map Slot.minimum) i) = t)
    (hzlt : z < number (ss.map Slot.minimum))
    (hcut : (2 * z - t) * (hi - 1) ≤ t) :
    HeadRangeClosed ss r lo hi := by
  intro q _ hqhi hq _
  let b : Box := ⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩
  intro xs ys hfit hcoord hw hprim
  have hv : PrimeCoordinates b.minimum :=
    minimum_valid hfit.1 (primeCoordinates_left hcoord)
  have hminimum : b.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [b, Box.minimum, Slot.minimum]
  have hcut' : 2 * (z * q) ≤ t * (1 + q) := by
    have hq' : q ≤ hi - 1 := by omega
    have h₁ := (Nat.mul_le_mul_left (2 * z - t) hq').trans hcut
    have h₂ := Nat.mul_le_mul_right q (show 2 * z ≤ 2 * z - t + t by omega)
    rw [Nat.add_mul] at h₂
    rw [← Nat.mul_assoc, Nat.mul_add]
    simp only [Nat.mul_one]
    omega
  have hdcoords : decrement b.minimum i = decrement (ss.map Slot.minimum) i ++ [(q, 1)] := by
    rw [hminimum, decrement_append_left (by simpa using hi')]
  have hdn : number (decrement b.minimum i) = z * q := by
    rw [hdcoords, number_append, hz]
    simp [number]
  have hds : divisorSum (decrement b.minimum i) = t * (1 + q) := by
    rw [hdcoords, divisorSum_append, ht]
    simp [divisorSum, powerSum]
  have hdnd : ¬ (number (decrement b.minimum i)).Deficient := by
    rw [deficient_iff_divisorSum_lt (decrement_coordinates hv i), hdn, hds]
    exact hcut'.not_gt
  have hdnlt : number (decrement b.minimum i) < number b.minimum := by
    rw [hdn, show number b.minimum = _ from product_after_head ss q]
    exact Nat.mul_lt_mul_of_pos_right hzlt hq.pos
  have hminDvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit.1) _
  have hdvd := (decrement_dvd b.minimum i).trans hminDvd
  have hlt := hdnlt.trans_le (Nat.le_of_dvd hw.1.pos hminDvd)
  exact hdnd (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_jump_next {ss : List Slot} {B p stop r : ℕ}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).ClosedBelow B)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hsize hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have hsplit : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [hsplit] at hcoord hsize hw hprim
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hsize hw hprim
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hsize hw hprim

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
      have hlt : d < n := by
        have h₂ := Nat.mul_le_mul_right d hd
        omega
      have hmod : n % d ≠ 0 := by
        intro hmod
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h₁ | hn
        · omega
        · omega
      exact (if_neg hmod).trans (ih (d + 2) (by omega))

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
    · exact (Nat.le_add_right _ _).trans (ih _)

theorem firstAllowedOdd_odd {p : ℕ} (hp : Odd p) (fuel : ℕ) : Odd (firstAllowedOdd p fuel) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hp
    · exact ih (by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩)

theorem firstAllowedOdd_le_prime {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hprime : q.Prime) (hle : p ≤ q) (fuel : ℕ) : firstAllowedOdd p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact hle
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hle
    · next h =>
      have hneq : p ≠ q := by
        intro he
        subst q
        exact h (mayBeOddPrime_of_prime hprime)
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
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.trans_le (firstAllowedOdd_ge _ _)
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (Nat.le_add_right _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hlo, _, hprime, hodd, _, ht'⟩ := ht
      have hfirst := firstAllowedOdd_le_prime hp hodd hprime hlo 32
      have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨hfirst, ih hodd' (tailFits_weaken (by omega) ht')⟩

private theorem tailFits_prime_pos {p : ℕ} {xs : Coordinates} (ht : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨_, _, hq, _, he, htail⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hq, he⟩
    · exact ih htail y hy

theorem tailPrimeFloor_product_le {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    {r : ℕ} (hr : r ≤ xs.length) : (tailPrimeFloor p r).prod ≤ number xs := by
  exact number_ge_floor_product (tailPrimeFloor_correct hp ht _)
    (by simpa only [tailPrimeFloor_length] using hr) (tailFits_prime_pos ht)

theorem closeBelow_of_ranked_minimum_ge {b : Box} {B : ℕ} (hodd : Odd b.next)
    (hB : B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) : b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt _ _
  have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hcoord).1) (minimum_dvd hf)
  have hy' := tailPrimeFloor_product_le hodd ht hy.ge
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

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
    rw [ih (fun q hq => h q (by simp [hq])), ← div_mul_div_comm, limitingIndex, Nat.cast_sub hp]
    simp

private theorem ranked_floor_den_pos {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Nat.mul_pos (by omega : 0 < p - 1) (ih (fun q hq => h q (by simp [hq])))

theorem close_of_ranked_upper {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hbound : rankedUpperNum b ≤ 2 * rankedUpperDen b) : b.Closed := by
  intro xs ys ⟨hslots, htail, hlen⟩ hvalid hw _
  let ps := tailPrimeFloor b.next b.remaining
  have hp : ∀ q ∈ ps, 1 < q := tailPrimeFloor_gt_one hnext _
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem hslots hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have hden : 0 < rankedUpperDen b := Nat.mul_pos (slot_den_pos hslot) (ranked_floor_den_pos hp)
  have hupper : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq hslot, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  have hrat := floorIndex_upper (tailPrimeFloor_correct hodd htail b.remaining)
    (by simpa only [tailPrimeFloor_length] using hlen.le) hp
  have hle : ((xs ++ ys).map (fun x => index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (mul_le_mul (slot_prod_upper hslots) hrat (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper hslots))).trans hupper
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hle
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge hle

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_fix_slot_of_size {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false) (hodd : Odd b.next)
    (hB : B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum *
      (tailPrimeFloor b.next b.remaining).prod)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B :=
  closeBelow_split_slot hi hf hfixed (closeBelow_of_ranked_minimum_ge hodd hB)

def sizeFixedSlot (B : ℕ) (b : Box) : Option (ℕ × Slot) :=
  let floor := (tailPrimeFloor b.next b.remaining).prod
  ((List.range b.slots.length).filterMap fun i => b.slots[i]?.map fun s => (i, s)).find?
    fun (i, s) => !s.fixed &&
      decide (B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum * floor)

theorem sizeFixedSlot_closes {B i : ℕ} {b : Box} {s : Slot}
    (h : sizeFixedSlot B b = some (i, s)) (hodd : Odd b.next)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  unfold sizeFixedSlot at h
  have hmem := List.find?_some h
  have hprune := List.mem_of_find?_eq_some h
  obtain ⟨j, _, hslot⟩ := List.mem_filterMap.mp hprune
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp hslot
  cases he
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmem
  exact closeBelow_fix_slot_of_size hu hmem.1 hodd hmem.2 hfixed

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
  have hsum : powerSum p (e + 1) = p * powerSum p e + 1 := by
    simp only [powerSum_eq_sum]
    exact geom_sum_succ
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold index
  rw [hsum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, pow_succ',
    mul_div_mul_left _ _ hp0]

private theorem index_mono_exponent {p : ℕ} (hp : 0 < p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  rw [index_succ_of_pos hp]
  exact le_add_of_nonneg_right (by positivity)

private theorem index_antitone_base {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (e : ℕ) :
    index q e ≤ index p e := by
  induction e with
  | zero => simp [index, powerSum]
  | succ e ih =>
    rw [index_succ_of_pos hp, index_succ_of_pos (hp.trans_le hpq)]
    have hpR : (0 : ℚ) < p := by exact_mod_cast hp
    have hpqR : (p : ℚ) ≤ q := by exact_mod_cast hpq
    exact add_le_add ih (one_div_le_one_div_of_le (pow_pos hpR _)
      (pow_le_pow_left₀ hpR.le hpqR _))

def NumericalFit (s : Slot) (x : ℕ × ℕ) : Prop :=
  1 < s.prime ∧ s.prime ≤ x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

theorem index_le_of_numericalFit {s : Slot} {x : ℕ × ℕ} {e : ℕ}
    (hx : NumericalFit s x) (he : x.2 ≤ e) : index x.1 x.2 ≤ index s.prime e :=
  have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
  (index_antitone_base hp hx.2.1 _).trans (index_mono_exponent hp he)

private theorem numericalFit_of_slotFits {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) : List.Forall₂ NumericalFit ss xs := by
  apply h.imp
  intro s x hx
  obtain ⟨hp, hq, he, hfix⟩ := hx
  exact ⟨hq ▸ hp.one_lt, hq.le, he, hfix⟩

private theorem numericalFit_of_rankFloor {ps : List ℕ} {xs : Coordinates} {p : ℕ}
    (hr : RankFloor ps xs) (hl : ps.length = xs.length)
    (hps : ∀ q ∈ ps, 1 < q) (ht : TailFits p xs) :
    List.Forall₂ NumericalFit (ps.map floorSlot) xs := by
  induction ps generalizing xs p with
  | nil =>
    have hx : xs = [] := List.length_eq_zero_iff.mp hl.symm
    subst xs
    exact .nil
  | cons q ps ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨t, e⟩ := x
      obtain ⟨hle, htail⟩ := hr
      obtain ⟨_, _, _, _, he, ht'⟩ := ht
      exact .cons ⟨hps q (by simp), hle, he, by simp [floorSlot]⟩
        (ih htail (by simpa using hl) (fun q' hq' => hps q' (List.mem_cons_of_mem _ hq')) ht')

private theorem numericalFit_pow_le {s : Slot} {x : ℕ × ℕ} (h : NumericalFit s x) :
    s.prime ^ s.exponent ≤ x.1 ^ x.2 :=
  (Nat.pow_le_pow_right (Nat.zero_lt_one.trans h.1) h.2.2.1).trans
    (Nat.pow_le_pow_left h.2.1 _)

private theorem numericalFit_minimum_pos_le {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ number (ss.map Slot.minimum) ≤ number xs := by
  induction h with
  | nil => exact ⟨Nat.one_pos, le_rfl⟩
  | @cons s x ss xs hx _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum]
    exact ⟨Nat.mul_pos (pow_pos (Nat.zero_lt_one.trans hx.1) _) ih.1,
      Nat.mul_le_mul (numericalFit_pow_le hx) ih.2⟩

private theorem numericalFit_cap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ NumericalFit ss xs)
    (hsize : number xs < number (ss.map Slot.minimum) * (R + 1)) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs := by
  induction h with
  | nil => exact .nil
  | @cons s x ss xs hx ht ih =>
    simp only [List.map_cons, number_cons, Slot.minimum] at hsize
    have htail := numericalFit_minimum_pos_le ht
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hsizeTail : number xs < number (ss.map Slot.minimum) * (R + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := s.prime ^ s.exponent)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (numericalFit_pow_le hx)).trans_lt hsize
    have hpower : s.prime ^ (x.2 - s.exponent) ≤ R := by
      by_contra! hh
      have hmul : (s.prime ^ s.exponent * number (ss.map Slot.minimum)) *
          s.prime ^ (x.2 - s.exponent) ≤ x.1 ^ x.2 * number xs := by
        calc
          _ = s.prime ^ x.2 * number (ss.map Slot.minimum) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hx.2.2.1]
          _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) htail.2
      exact hsize.not_ge ((Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hh)).trans hmul)
    have he : x.2 ≤ (exponentCapSlot R s).2 := by
      cases hf : s.fixed
      · have hh := Nat.le_log_of_pow_le hx.1 hpower
        simp only [exponentCapSlot, hf, Bool.false_eq_true, if_false]
        have hle := hx.2.2.1
        omega
      · simp [exponentCapSlot, hf, hx.2.2.2 hf]
    exact .cons ⟨hx, he⟩ (ih hsizeTail)

private theorem indices_le_exponentCap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    (xs.map (fun x => index x.1 x.2)).prod ≤
      ((ss.map (exponentCapSlot R)).map (fun x => index x.1 x.2)).prod := by
  induction h with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    have hhead : index x.1 x.2 ≤ index (exponentCapSlot R s).1 (exponentCapSlot R s).2 :=
      index_le_of_numericalFit hx.1 hx.2
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul hhead ih (coordinate_prod_nonneg xs) (index_nonneg _ _)

theorem numericalFit_of_matches {b : Box} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys) :
    List.Forall₂ NumericalFit (exponentCapSlots b) (xs ++ ys) := by
  obtain ⟨hslots, ht, hl⟩ := hmatch
  exact List.rel_append (numericalFit_of_slotFits hslots)
    (numericalFit_of_rankFloor (tailPrimeFloor_correct hodd ht b.remaining)
      ((tailPrimeFloor_length b.next b.remaining).trans hl.symm)
      (tailPrimeFloor_gt_one hnext _) ht)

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
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hsize : number (xs ++ ys) < B) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot (exponentBudget B b) s).2)
      (exponentCapSlots b) (xs ++ ys) := by
  let ps := tailPrimeFloor b.next b.remaining
  let ss := exponentCapSlots b
  let A := number b.minimum * ps.prod
  let R := exponentBudget B b
  have hfit : List.Forall₂ NumericalFit ss (xs ++ ys) := numericalFit_of_matches hnext hodd hmatch
  have hAeq : number (ss.map Slot.minimum) = A := exponentCapSlots_minimum_eq b
  have hA : 0 < A := hAeq ▸ (numericalFit_minimum_pos_le hfit).1
  have hnextSize : B - 1 < A * (R + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hA]
    exact Nat.lt_succ_self _
  have hR : number (xs ++ ys) < number (ss.map Slot.minimum) * (R + 1) := by
    rw [hAeq]
    omega
  exact numericalFit_cap hfit hR

theorem abundancyIndex_le_exponentCap_of_matches_below {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hcoords : PrimeCoordinates (xs ++ ys)) (hsize : number (xs ++ ys) < B) :
    (number (xs ++ ys)).abundancyIndex ≤
      (divisorSum (exponentCapCoordinates B b) : ℚ) / (number (exponentCapCoordinates B b) : ℚ) := by
  have h := indices_le_exponentCap (match_capped_numericalFit hnext hodd hmatch hsize)
  change _ ≤ ((exponentCapCoordinates B b).map (fun x => index x.1 x.2)).prod at h
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at h
  exact h

theorem closeBelow_of_exponentCap {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcap : divisorSum (exponentCapCoordinates B b) ≤ 2 * number (exponentCapCoordinates B b)) :
    b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  have h := abundancyIndex_le_exponentCap_of_matches_below hnext hodd hmatch hcoords hsize
  let z := (number (exponentCapCoordinates B b) : ℚ)
  have hz : 0 ≤ z := by positivity
  have hh : (divisorSum (exponentCapCoordinates B b) : ℚ) ≤ 2 * z := by
    dsimp only [z]
    exact_mod_cast hcap
  have hle : (divisorSum (exponentCapCoordinates B b) : ℚ) / z ≤ 2 := by
    refine (div_le_div_of_nonneg_right hh hz).trans ?_
    by_cases h0 : z = 0
    · simp [h0]
    · simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (h.trans hle)

theorem exponentCapOk_closes {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : exponentCapOk B b = true) : b.ClosedBelow B :=
  closeBelow_of_exponentCap hnext hodd (of_decide_eq_true h)

private def freezeSlot (R : ℕ) (s : Slot) : Slot :=
  {s with fixed := s.fixed || decide (R < s.prime)}

def freezeSizeSlots (B : ℕ) (b : Box) : Box :=
  {b with slots := b.slots.map (freezeSlot (exponentBudget B b))}

private theorem slots_fit_frozen {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (hf : List.Forall₂ Slot.Fits ss xs)
    (hcap : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    List.Forall₂ Slot.Fits (ss.map (freezeSlot R)) xs := by
  induction hf with
  | nil => exact .nil
  | @cons s x ss xs hs _ ih =>
    cases hcap with
    | cons hc hcs =>
      refine .cons ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩ (ih hcs)
      intro hfix
      change (s.fixed || decide (R < s.prime)) = true at hfix
      obtain hf | hsmall := Bool.or_eq_true_iff.mp hfix
      · exact hs.2.2.2 hf
      · have hlog : Nat.log s.prime R = 0 := Nat.log_of_lt (of_decide_eq_true hsmall)
        apply Nat.le_antisymm hs.2.2.1
        have hre := hc.2
        simp only [exponentCapSlot, hlog, Nat.add_zero, ite_self] at hre
        exact hre

theorem freezeSizeSlots_closes {B : ℕ} {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedBelow B) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw hproper
  have hslots := List.forall₂_take b.slots.length
    (match_capped_numericalFit hnext hodd hmatch hsize)
  rw [hmatch.1.length_eq] at hslots
  have hx : (exponentCapSlots b).take xs.length = b.slots := by
    rw [← hmatch.1.length_eq]
    simp [exponentCapSlots]
  rw [hx, List.take_left] at hslots
  exact h xs ys ⟨slots_fit_frozen hmatch.1 hslots, hmatch.2⟩ hcoords hsize hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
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
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := divisorListOk_sound hd
  exact cover_mono hsub (cover_of_growIntervalOk hnodup
    (cover_of_bitIntervalOk (List.nodup_append.mp hnodup).1 hb) hg)

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def divisorsFromCoordinates : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs =>
    let ds := divisorsFromCoordinates fs
    (List.range (e + 1)).flatMap (fun i => ds.map (fun d => d * p ^ i))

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

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def bestDeletionBound (ss : List Slot) (stop : ℕ) : Option (ℕ × ℕ) :=
  let fs := ss.map Slot.minimum
  (List.range ss.length).foldl (fun best i =>
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    let d := 2 * z - t
    let jump := if d = 0 then stop else min stop (t / d + 1)
    if z < number fs && (best.map Prod.snd).getD 0 < jump then some (i, jump) else best) none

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
    (hlt : q < nextThreshold b)
    (hdef : divisorSum b.minimum < 2 * number b.minimum) :
    (2 * number b.minimum - divisorSum b.minimum) * q ≤ divisorSum b.minimum := by
  let d := 2 * number b.minimum - divisorSum b.minimum
  have hd : 0 < d := Nat.sub_pos_of_lt hdef
  let k := divisorSum b.minimum / d
  have hqk : q ≤ k := by
    obtain ⟨a, ha⟩ := hq
    change q < 2 * ((k + 1) / 2) + 1 at hlt
    omega
  exact (Nat.mul_le_mul_left d hqk).trans (Nat.mul_div_le _ _)

def chooseWideSlot (b : Box) : Option ℕ :=
  let num := (b.slots.map Slot.upperNum).prod
  let den := (b.slots.map Slot.upperDen).prod
  let limit := if b.remaining = 1 then
      if num < 2 * den && (2 * den - 1) / (2 * den - num) - b.next < 20
      then b.next else 0
    else if b.remaining = 2 && 100 < b.next then b.next * b.next else b.next
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (limit = 0 || b.remaining = 0 || key < limit) &&
        key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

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
      (fun j => decide ((first + j) % 2 = 0) || !mayBeOddPrime (first + j))
  | .point ds =>
    let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
    decide (2 * number b.minimum ≤ divisorSum b.minimum) &&
      minimumOk (fun _ => ds) b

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
    intro q hlo hhi hp ho
    change q < stop at hhi
    have hno := h (q - first) (List.mem_range.mpr (by omega))
    rw [show first + (q - first) = q by omega] at hno
    rcases hno with he | hnp
    · obtain ⟨k, hk⟩ := ho
      omega
    · exact (Bool.false_ne_true (hnp.symm.trans (mayBeOddPrime_of_prime hp))).elim
  | point ds =>
    simp only [sweepActionOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact headRange_single (fun _ _ => minimumOk_closes h.1 h.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def divisorsAtMost : Coordinates → ℕ → List ℕ
  | [], B => if 1 ≤ B then [1] else []
  | (p, e) :: fs, B =>
    (List.range (e + 1)).flatMap (fun i =>
      let w := p ^ i
      if w ≤ B then (divisorsAtMost fs (B / w)).map (fun d => d * w)
      else [])

def cappedExponent (p cap : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => if p ^ (e + 1) ≤ cap then e + 1 else cappedExponent p cap e

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def readVarNat : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ | _, [] => none
  | fuel + 1, b :: bs =>
    if b < 128 then some (b, bs)
    else (readVarNat fuel bs).map (fun (n, rest) => (b % 128 + 128 * n, rest))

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

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def minimumNeedsWitness (b : Box) : Bool := !minimumOk (fun _ => []) b

structure PointReplay where
  verify : Box → List ℕ → Option (List ℕ)
  sound : ∀ {b data tail}, verify b data = some tail → b.Closed

def PointReplay.ofDivisors (read : Box → List ℕ → Option (List ℕ × List ℕ)) : PointReplay where
  verify b data := do
    let (ds, tail) ← read b data
    if witnessOk (number b.minimum) (divisorSum b.minimum) ds then some tail else none
  sound := by
    intro b data tail h
    obtain ⟨⟨ds, tail'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · exact witnessOk_closes ‹_›
    · contradiction

def consumeMinimum (checkPoint : PointReplay) (b : Box) (data : List ℕ) : Option (List ℕ) :=
  if minimumNeedsWitness b then checkPoint.verify b data else some data

theorem consumeMinimum_closes
    {readPoint : PointReplay} {b : Box} {data tail : List ℕ}
    (hnd : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : consumeMinimum readPoint b data = some tail) : b.Closed := by
  unfold consumeMinimum minimumNeedsWitness at h
  split at h
  · exact readPoint.sound h
  · next hn =>
    have hm : minimumOk (fun _ => []) b = true := by simpa using hn
    exact minimumOk_closes hnd hm

def divisorOfRank (rank : ℕ) (xs : Coordinates) : ℕ :=
  let result := xs.reverse.foldl (fun (r, value) (p, e) =>
    (r / (e + 1), value * p ^ (r % (e + 1)))) (rank, 1)
  result.2

def rankDivisorList (fs : Coordinates) (gaps : List ℕ) : List ℕ :=
  let result := gaps.foldl (fun (previous, ds) gap =>
    let rank := previous + gap
    (rank, divisorOfRank (rank - 1) fs :: ds)) (0, [])
  sortDivisors 20 result.2

def decodeRankDivisors (fs : Coordinates) (bs : List ℕ) :
    Option (List ℕ × List ℕ) := do
  let (ds, rest) ← readLengthPrefixed bs
  pure (rankDivisorList fs ds, rest)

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
    obtain ⟨⟨a, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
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
    · intro q hlo hhi
      omega
    · contradiction
  | succ fuel ih =>
    simp only [consumeSweep] at h
    split at h
    · contradiction
    · next hl =>
      obtain ⟨⟨next, rest⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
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
    · next i jump heq =>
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

inductive ClosedCuts : List Box → Prop
  | nil : ClosedCuts []
  | cons {b : Box} {bs : List Box} : b.Closed → ClosedCuts bs → ClosedCuts (b :: bs)

theorem ClosedCuts.closedOfMem {cuts : List Box} (hcuts : ClosedCuts cuts)
    {b : Box} (hb : b ∈ cuts) : b.Closed := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def boundedSweepEnd (B : ℕ) (b : Box) : ℕ :=
  min (nextThreshold b) (2 * (((B - 1) / number b.minimum + 1) / 2) + 1)

private theorem boundedSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier}
    (h : consumeWholeSweep readSweep b (boundedSweepEnd B b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  rcases b with ⟨ss, p, r⟩
  change r = 1 at hr
  subst r
  apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
  intro q hq hqhi hp hodd
  by_cases hcut : q < boundedSweepEnd B ⟨ss, p, 1⟩
  · exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hcut hp hodd) B
  · intro xs ys hm hv hlt _ _
    have hy : ys = [] := List.length_eq_zero_iff.mp hm.2.2
    have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hv).1) (minimum_dvd hm.1)
    have hmpos : 0 < number (ss.map Slot.minimum) := by
      have hvalid := minimum_valid hm.1 (primeCoordinates_left hv)
      simp only [List.map_append, List.map_cons, List.map_nil] at hvalid
      exact number_pos (primeCoordinates_left hvalid).1
    have hu : (B - 1) / number (ss.map Slot.minimum) < q := by
      unfold boundedSweepEnd at hcut
      change ¬ q < min (nextThreshold ⟨ss, p, 1⟩)
        (2 * (((B - 1) / number (ss.map Slot.minimum) + 1) / 2) + 1) at hcut
      omega
    have hsize := Nat.lt_mul_of_div_lt hu hmpos
    rw [Nat.mul_comm] at hsize
    dsimp only at hx
    rw [List.map_append] at hx
    change number (ss.map Slot.minimum ++ [(q, 1)]) ≤ number xs at hx
    rw [number_append, number_cons] at hx
    simp only [pow_one, show number [] = 1 from rfl, mul_one] at hx
    simp only [hy, List.append_nil] at hlt
    omega

private theorem thresholdSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier} {limited : Bool}
    (h : consumeWholeSweep readSweep b
      (if limited then boundedSweepEnd B b else nextThreshold b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  cases limited
  · rcases b with ⟨ss, p, r⟩
    change r = 1 at hr
    subst r
    apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
    intro q hq hqhi hp hodd
    exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hqhi hp hodd) B
  · exact boundedSweep_closes h hrest hr

private theorem closeBelow_skip_composites {ss : List Slot} {B p r fuel : ℕ}
    (hodd : Odd p) (h : (⟨ss, firstAllowedOdd p fuel, r + 1⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B :=
  closeBelow_jump_next h fun _ hlo hhi hp hq =>
    (hhi.not_ge (firstAllowedOdd_le_prime hodd hq hp hlo fuel)).elim

private def normalizeSlots (fast : Bool) (B : ℕ) (b : Box) : Box :=
  if fast then freezeSizeSlots B b else b

private theorem normalizeSlots_closedBelow {B : ℕ} {b : Box} (fast : Bool)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : (normalizeSlots fast B b).ClosedBelow B) : b.ClosedBelow B := by
  cases fast
  · exact h
  · exact freezeSizeSlots_closes hlo hodd h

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
              else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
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
    (hcut : ∀ box, cut box = true → box.ClosedBelow B)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel b data = some tail) :
    b.ClosedBelow B := by
  induction fuel generalizing b data tail with
  | zero => contradiction
  | succ fuel ih =>
    rw [replayWithSizeLimit] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact closeBelow_of_ranked_minimum_ge hodd (of_decide_eq_true (Bool.and_eq_true_iff.mp ‹_›).2)
    split at h
    · exact exponentCapOk_closes hlo hodd ((Bool.and_eq_true_iff.mp ‹_›).2)
    apply normalizeSlots_closedBelow (limited && fast) hlo hodd
    have hlo' : 1 < (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hlo
    have hodd' : Odd (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hodd
    dsimp only at h
    generalize hbox : normalizeSlots (limited && fast) B b = normalized at h ⊢
    rw [hbox] at hlo' hodd'
    clear hlo hodd
    rename_i h_cut h_min h_cap
    clear h_cut h_min h_cap hbox b
    have hlo := hlo'
    have hodd := hodd'
    clear hlo' hodd'
    split at h
    · next i s hsize =>
      have hsize' : sizeFixedSlot B normalized = some (i, s) := by cases limited <;> cases fast <;> simp_all
      exact sizeFixedSlot_closes hsize' hodd (ih hlo hodd h)
    · split at h
      · exact closedBelow_of_closed (close_of_ranked_upper hlo hodd ‹_›) B
      obtain ⟨⟨closed, input⟩, hprune, h⟩ := Option.bind_eq_some_iff.mp h
      cases closed
      · simp only [Bool.false_eq_true, if_false] at h
        obtain ⟨⟨split, rest⟩, hsplit, h⟩ := Option.bind_eq_some_iff.mp h
        cases split with
        | some row =>
          obtain ⟨i, s⟩ := row
          dsimp only at h
          obtain ⟨mid, hfixed, hraise⟩ := Option.bind_eq_some_iff.mp h
          apply oddSplit.sound hsplit _ (ih hlo hodd hraise)
          intro heven
          rw [if_pos heven] at hfixed
          exact ih hlo hodd hfixed
        | none =>
          dsimp only at h
          split at h
          · exact closedBelow_of_closed (consumeMinimum_closes ‹_› h) B
          next hnondef =>
            split at h
            next hguard =>
              obtain ⟨hr, hnext⟩ : 0 < normalized.remaining ∧ normalized.next < nextThreshold normalized := by simpa using hguard
              obtain ⟨mid, hmid, hend⟩ := Option.bind_eq_some_iff.mp h
              have hskip := ih (hlo.trans hnext) (nextThreshold_odd _) hend
              rcases normalized with ⟨ss, p, r⟩
              cases r with
              | zero => exact (Nat.lt_irrefl 0 hr).elim
              | succ r =>
                cases r with
                | zero => exact thresholdSweep_closes (limited := limited) (by simpa using hmid) hskip rfl
                | succ r =>
                  apply closeBelow_jump_next hskip
                  intro q _ hq _ ho
                  apply closedBelow_of_closed _ B
                  apply close_nondeficient_squarefree_prefix (by omega)
                  have hnd : divisorSum (ss.map Slot.minimum) <
                      2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
                  have hu := threshold_odd_product_le ho hq hnd
                  have hbase := Nat.mul_le_mul_right q
                    (show 2 * number (ss.map Slot.minimum) ≤
                      2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
                        divisorSum (ss.map Slot.minimum) by omega)
                  rw [Nat.add_mul] at hbase
                  rw [Nat.mul_add, Nat.mul_one]
                  exact le_trans hbase (Nat.add_le_add_right hu _)
            next =>
              split at h
              next i s hs =>
                have hi : normalized.slots[i]? = some s := by
                  obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
                  cases hg : normalized.slots[j]? <;> simp_all
                split at h
                · contradiction
                · have hf : s.fixed = false := by simp_all
                  obtain ⟨mid, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
                  exact closeBelow_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
              next =>
                rcases normalized with ⟨ss, p, r⟩
                cases r with
                | zero => contradiction
                | succ r =>
                  dsimp only at h
                  split at h
                  · exact closeBelow_skip_composites hodd
                      (ih (hlo.trans_le (firstAllowedOdd_ge _ _)) (firstAllowedOdd_odd hodd _) h)
                  · obtain ⟨mid, hskip, htake⟩ := Option.bind_eq_some_iff.mp h
                    have hodd' : Odd (p + 2) := by
                      obtain ⟨k, hk⟩ := hodd
                      exact ⟨k + 1, by dsimp at hk; omega⟩
                    have hlo' : 1 < p + 2 := by dsimp at hlo; omega
                    apply closeBelow_split_next hodd (ih hlo' hodd' hskip)
                    intro hp
                    exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)
      · exact prune.sound hprune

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
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

private theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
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
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

private theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

private theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range (C + 1 - G)).all (fun j =>
    (List.range G).any (fun i => bits.testBit (j + i)))

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, List.all_eq_true, List.any_eq_true, List.mem_range] at h
  obtain ⟨i, hi, hbit⟩ := h j (by omega)
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hbit⟩

def lowModulusOk (ds : List ℕ) (C M : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range C).all (fun i => !(decide (M ∣ i)) || bits.testBit i)

theorem lowModulusOk_sound {ds : List ℕ} {C M : ℕ} (hn : ds.Nodup)
    (h : lowModulusOk ds C M = true) : ∀ i < C, M ∣ i → HasSubsetSum ds.toFinset i := by
  intro i hi hd
  simp only [lowModulusOk, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact testBit_subsetBits hn ((h i hi).resolve_left fun hno => hno hd)

theorem pseudoperfect_of_central_and_modulus {n C M : ℕ}
    (hA : n.Abundant) (hc : C ≤ n)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hsmall : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x)
    (hm : M ∣ 2 * n) (hs : M ∣ ∑ d ∈ n.divisors, d) : n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have ha : n < T := hA
  have heq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at heq
  have hdvd : M ∣ excess := by
    have hd := Nat.dvd_sub hs hm
    rwa [heq, show T + n - 2 * n = excess by dsimp [excess]; omega] at hd
  have hwitness : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < C
    · exact hsmall excess h hdvd
    · exact hcover excess (by omega) (by dsimp [excess]; omega : excess ≤ T - C)
  obtain ⟨t, ht, hsum⟩ := hwitness
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at hdiff
  dsimp [excess] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hcovered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hlow : DenseLowSums u.properDivisors C G)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk hprimes
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using hcovered
  | prime_mul q k hq ih =>
    intro hkq hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hkq
    have hcov := ih hk (fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q))
    let n := u * k
    have hn : 0 < n := Nat.mul_pos hu hk
    have hun : u ∣ n := dvd_mul_right u k
    have hsub := properDivisorSubsetOfDvd hn hun
    have hgap : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Finset.sum_le_sum_of_subset hsub))
        hcov (hlow.mono hsub)
    obtain ⟨hqu, hbound⟩ := hprimes q hq (dvd_mul_right q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have hqv : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have hqn : q ∣ n := dvd_mul_of_dvd_left hqu k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' hqn
    have hvn : v * q ^ n.factorization q = n :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have hsubv : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd hun q)
    have hbudget : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      hbound.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubv) 1)
    have hlift := cover_raise_existing_prime (C := C) (G := G) hv hq hqv ha
      (by simpa only [hvn] using hgap) (by simpa only [hvn] using hcov) hbudget
    simpa only [hvn, n, Nat.mul_assoc, mul_comm k q] using hlift

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem freshPrime_deficiency_lt {u s t r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hs : s ≤ 2 * u)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u := by
  have huq : (0 : ℚ) < u := by exact_mod_cast hu
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have htq0 : (0 : ℚ) < t := zero_lt_one.trans htq
  have hz : (0 : ℚ) < ((t : ℚ) - 1) / t := div_pos (sub_pos.mpr htq) htq0
  have hrecip : ((t : ℚ) / ((t : ℚ) - 1)) ^ r =
      ((((t : ℚ) - 1) / t) ^ r)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hrecip, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos hz r)] at hratio
  have hzsub : ((t : ℚ) - 1) / t - 1 = -(1 / (t : ℚ)) := by
    rw [sub_div, div_self htq0.ne', sub_sub_cancel_left]
  have hbern := one_add_mul_sub_le_pow ((by norm_num : (-1 : ℚ) ≤ 0).trans hz.le) r
  rw [hzsub, mul_neg, ← sub_eq_add_neg, mul_one_div] at hbern
  have hmul := mul_lt_mul_of_pos_right
    ((lt_div_iff₀ huq).mp ((mul_le_mul_of_nonneg_left hbern (by norm_num : (0 : ℚ) ≤ 2)).trans_lt
      hratio)) htq0
  have hclear : 2 * (1 - (r : ℚ) / t) * (u : ℚ) * (t : ℚ) =
      2 * (u : ℚ) * (t : ℚ) - 2 * (r : ℚ) * (u : ℚ) := by
    calc
      _ = 2 * (u : ℚ) * ((1 - (r : ℚ) / t) * (t : ℚ)) := by ring
      _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ htq0.ne']; ring
  rw [hclear] at hmul
  have hq : (2 * (u : ℚ) - s) * (t : ℚ) < 2 * (r : ℚ) * (u : ℚ) := by
    nlinarith only [hmul]
  exact_mod_cast (show (((2 * u - s : ℕ) : ℚ) * (t : ℚ)) < 2 * (r : ℚ) * (u : ℚ) by
    simpa only [Nat.cast_sub hs, Nat.cast_mul, Nat.cast_ofNat] using hq)

theorem freshPrimeBudget_of_ratio {u s t P r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hus : u ≤ s) (hs : s ≤ 2 * u) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u ∧ (P - 2 * r) * u < P * (s - u) := by
  have htbudget := freshPrime_deficiency_lt hu ht hs hratio
  have hPbudget := (Nat.mul_le_mul_left (2 * u - s) hPt).trans_lt htbudget
  have hsum : 2 * u - s + (s - u) = u := by omega
  have h₁ := congrArg (fun n : ℕ => P * n) hsum
  have h₂ := congrArg (fun n : ℕ => n * u) (Nat.sub_add_cancel hP)
  simp only [Nat.mul_add, Nat.add_mul] at h₁ h₂
  rw [Nat.mul_comm (2 * u - s) P] at hPbudget
  exact ⟨htbudget, by omega⟩

theorem freshPrimeBudget {u t P r : ℕ} (hu : 0 < u) (hdef : u.Deficient)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < u.abundancyIndex * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hsum : (∑ d ∈ u.divisors, d) = (∑ d ∈ u.properDivisors, d) + u :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hus : u ≤ ∑ d ∈ u.divisors, d := by omega
  have hs : (∑ d ∈ u.divisors, d) ≤ 2 * u := by
    unfold Nat.Deficient at hdef
    omega
  have h := freshPrimeBudget_of_ratio hu ht hus hs hP hPt hratio
  simpa only [hsum, Nat.add_sub_cancel_right] using h

theorem abundancyIndex_le_pow_of_fresh_primes {v t r : ℕ} (hv : 0 < v) (ht : 1 < t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    v.abundancyIndex ≤ ((t : ℚ) / ((t : ℚ) - 1)) ^ r := by
  let localIndex (p : ℕ) : ℚ :=
    (∑ i ∈ Finset.range (v.factorization p + 1), (p : ℚ) ^ i) /
      (p : ℚ) ^ v.factorization p
  have hindex : v.abundancyIndex = ∏ p ∈ v.primeFactors, localIndex p := by
    have hsigma := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hv.ne'
    rw [ArithmeticFunction.sigma_one_apply] at hsigma
    simp only [mul_one] at hsigma
    rw [Nat.abundancyIndex, hsigma]
    conv_lhs => arg 2; rw [Nat.prod_primeFactors_pow_factorization hv.ne']
    simp only [localIndex, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have hone : (1 : ℚ) ≤ (t : ℚ) / ((t : ℚ) - 1) := by
    exact (one_le_div (sub_pos.mpr htq)).mpr (by linarith)
  rw [hindex]
  refine (Finset.prod_le_prod (g := fun _ => (t : ℚ) / ((t : ℚ) - 1))
    (fun p _ => ?_) (fun p hp => ?_)).trans ?_
  · unfold localIndex
    exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg p) _)
      (pow_nonneg (Nat.cast_nonneg p) _)
  · have hpq : (t : ℚ) ≤ p := by exact_mod_cast hmin p hp
    have hpq1 := htq.trans_le hpq
    calc
      localIndex p ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        unfold localIndex
        rw [div_le_div_iff₀ (pow_pos (show (0 : ℚ) < p by linarith) _) (sub_pos.mpr hpq1),
          geom_sum_mul, pow_succ]
        linarith
      _ ≤ (t : ℚ) / ((t : ℚ) - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr hpq1) (sub_pos.mpr htq)]
        nlinarith
  · rw [Finset.prod_const]
    exact pow_le_pow_right₀ hone hcard

theorem freshPrimeBudget_of_coprime_completion {u v t P r : ℕ}
    (hdef : u.Deficient) (hcop : u.Coprime v) (habund : (u * v).Abundant)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hu := Nat.pos_of_mul_pos_right habund.pos
  have hv := Nat.pos_of_mul_pos_left habund.pos
  have hidx := Nat.abundant_iff_two_lt_abundancyIndex.mp habund
  have hmul : (u * v).abundancyIndex = u.abundancyIndex * v.abundancyIndex := by
    simp only [Nat.abundancyIndex, hcop.sum_divisors_mul, Nat.cast_mul, div_mul_div_comm]
  rw [hmul] at hidx
  have huindex : 0 ≤ u.abundancyIndex := by unfold Nat.abundancyIndex; positivity
  exact freshPrimeBudget hu hdef ht hP hPt
    (hidx.trans_le (mul_le_mul_of_nonneg_left
      (abundancyIndex_le_pow_of_fresh_primes hv ht hcard hmin) huindex))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem erase_coordinate {fs : Coordinates} {p e : ℕ}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) :
    let rest := fs.erase (p, e)
    PrimeCoordinates rest ∧ p.Prime ∧ ¬p ∣ number rest ∧ number fs = number rest * p ^ e := by
  intro rest
  have hrest : PrimeCoordinates rest :=
    ⟨fun x hx => hv.1 x (List.erase_subset hx), hv.2.erase (p, e)⟩
  have hp := hv.1 (p, e) hm
  have hpw : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    List.pairwise_map.mpr (hv.2.imp fun h => Nat.ne_of_lt h)
  have hperm := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (hperm.map Prod.fst).nodup_iff.mp hpw
    exact (List.nodup_cons.mp hd).1
  have hfresh (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨hrest, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp hrest.1 hfresh), ?_⟩
  have hnum := (hperm.map (fun x => x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using hnum

theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact subsetSumIntervalReflect h hlo hhi x (by omega) hy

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
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem affine_mul_bound_of_le {base u a b c : ℕ}
    (hbase : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hbase).mp (le_trans (Nat.le_add_right _ _) h)
  have hd := Nat.mul_le_mul_left (b - a) hu
  have hb := Nat.sub_add_cancel hab
  have hb₁ := congrArg (· * base) hb
  have hb₂ := congrArg (· * u) hb
  rw [Nat.add_mul] at hb₁ hb₂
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
    (hbudget : FreshIntervalBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  let delta := 2 * u - ∑ d ∈ u.divisors, d
  let k := 2 * C - 1
  have hu := hbase.trans_le hle
  have hp0 : 0 < P := Nat.zero_le _ |>.trans_lt hP
  have hT : T < u := hdef
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
  have hdelta : 0 < delta := by dsimp [delta, T] at *; omega
  have hM0 : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle := Nat.le_of_dvd hdelta hM
  have ⟨hpbound, hTbound⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  change delta * p < 2 * r * u at hpbound
  change (P - 2 * r) * u < P * T at hTbound
  have ha₁ : (2 * r * G * P) * u + M * (k * P) ≤ (M * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.1
  have hb₁ : p * G + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hM0 hp0)).mp
    calc
      (p * G + k) * (M * P) ≤ (2 * r * G * P) * u + M * (k * P) := by
        have hm := Nat.mul_le_mul_right (G * P)
          ((Nat.mul_le_mul_right p hMle).trans hpbound.le)
        rw [Nat.add_mul]
        apply Nat.add_le_add
        · simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hm
        · exact le_of_eq (by ac_rfl)
      _ ≤ (M * (P - 2 * r)) * u := ha₁
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left M hTbound.le
  have ha₂ : P * u + k * P ≤ ((P + 1) * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.2
  have hb₂ : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hp0).mp
    calc
      (u + k) * P = P * u + k * P := by rw [Nat.add_mul, mul_comm u P]
      _ ≤ ((P + 1) * (P - 2 * r)) * u := ha₂
      _ ≤ ((P + 1) * T) * P := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left (P + 1) hTbound.le
      _ ≤ ((p + 1) * T) * P := by
        exact Nat.mul_le_mul_right P (Nat.mul_le_mul_right T (Nat.succ_le_succ hPt))
  have ha := cover_raise_coprime_prime_power_add (a := 0) hu hp hpu hC
    (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
  simp only [pow_zero, mul_one, zero_add, pow_one] at ha
  refine ha hcover (by dsimp [k] at hb₁; omega) ?_ a
  change u + 2 * C ≤ T + p * T + 1
  rw [Nat.add_mul, Nat.one_mul] at hb₂
  dsimp [k] at hb₂
  omega

theorem coordinatePrime_dvd_exists {p : ℕ} {ys : Coordinates} (hp : p.Prime)
    (hvalid : ∀ x ∈ ys, x.1.Prime) (hd : p ∣ number ys) : ∃ x ∈ ys, x.1 = p := by
  induction ys with
  | nil =>
    have h := Nat.dvd_one.mp (show p ∣ 1 by simpa [number] using hd)
    exact (hp.ne_one h).elim
  | cons y ys ih =>
    rw [number_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime (hvalid y (by simp))).mp (hp.dvd_of_dvd_pow h) with h | h
      · exact (hp.ne_one h).elim
      · exact ⟨y, by simp, h.symm⟩
    · obtain ⟨q, hq, he⟩ := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
      exact ⟨q, List.mem_cons_of_mem _ hq, he⟩

theorem primeFactors_card_number_le {ys : Coordinates} (hv : ∀ x ∈ ys, x.1.Prime) :
    (number ys).primeFactors.card ≤ ys.length := by
  have hsub : (number ys).primeFactors ⊆ (ys.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨x, hx, he⟩ := coordinatePrime_dvd_exists
      (Nat.prime_of_mem_primeFactors hp) hv (Nat.dvd_of_mem_primeFactors hp)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, he⟩)
  exact (card_le_card hsub).trans (by simpa using List.toFinset_card_le (ys.map Prod.fst))

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

private theorem tailFits_mono_start {xs : Coordinates} {p q : ℕ} (hle : p ≤ q)
    (h : TailFits q xs) : TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨u, e⟩ := x
    exact ⟨hle.trans h.1, h.2⟩

theorem cover_fresh_tail_with_lift {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hG : 0 < G)
    (lift : ∀ {x v p a}, base ≤ x → P ≤ p → p.Prime → ¬ p ∣ x → x.Deficient →
      x.Coprime v → (x * v).Abundant → v.primeFactors.card ≤ r →
      (∀ q ∈ v.primeFactors, p ≤ q) → M ∣ (2 * x - ∑ d ∈ x.divisors, d) →
      GapUpTo x G →
      Covered x.properDivisors C ((∑ d ∈ x.properDivisors, d) - C) →
      Covered (x * p ^ a).properDivisors C ((∑ d ∈ (x * p ^ a).properDivisors, d) - C))
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
  induction ys generalizing u with
  | nil => simpa [number] using hcover
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hPt, _, hp, _, he, htail'⟩ := htail
    have hu : 0 < u := hbase.trans_le hbu
    have hv' : PrimeCoordinates ys :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hv.2).2⟩
    have he' : 1 ≤ e := by omega
    have hnum : 1 < number ((p, e) :: ys) := by
      rw [number_cons]
      have hw : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos he'
      exact (hp.one_lt.trans_le hw).trans_le (Nat.le_mul_of_pos_right _ (number_pos hv'.1))
    have hdef : u.Deficient := hprim u (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hnum hu⟩)
    have hM := Nat.dvd_sub h2u hsigma
    have hpmin (q : ℕ) (hq : q ∈ (number ((p, e) :: ys)).primeFactors) : p ≤ q := by
      obtain ⟨x, hx, hxe⟩ := coordinatePrime_dvd_exists (Nat.prime_of_mem_primeFactors hq)
        hv.1 (Nat.dvd_of_mem_primeFactors hq)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hxe.symm ▸ le_rfl
      · exact hxe ▸ ((List.pairwise_cons.mp hv.2).1 x hx).le
    have hpu : u.Coprime p := by
      apply hcop.of_dvd_right
      rw [number_cons]
      exact (dvd_pow_self p (by omega : e ≠ 0)).trans (dvd_mul_right _ _)
    have hc : Covered (u * p ^ e).properDivisors C
        ((∑ d ∈ (u * p ^ e).properDivisors, d) - C) :=
      lift hbu hPt hp (hp.coprime_iff_not_dvd.mp hpu.symm) hdef
        hcop hA ((primeFactors_card_number_le hv.1).trans hr) hpmin hM
        (gapUpTo_of_central_and_low hG hCT hcover hlow) hcover
    let u' := u * p ^ e
    have hu' : 0 < u' := Nat.mul_pos hu (pow_pos hp.pos _)
    have hdiv : u ∣ u' := dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd hu' hdiv
    have heq : u * number ((p, e) :: ys) = u' * number ys := by
      rw [number_cons, Nat.mul_assoc]
    rw [heq] at hA hprim ⊢
    apply ih (hbu.trans (Nat.le_of_dvd hu' hdiv)) hv' _ _ _ hA hprim _ _
      (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub) hc
    · exact tailFits_mono_start (show P ≤ p + 2 by omega) htail'
    · exact (Nat.le_succ _).trans hr
    · apply Nat.Coprime.mul_left
      · apply hcop.of_dvd_right
        rw [number_cons]
        exact dvd_mul_left _ _
      · apply Nat.Coprime.pow_left
        exact coprime_coordinateProduct hp hv'.1
          (fun x hx => ((List.pairwise_cons.mp hv.2).1 x hx).ne)
    · change M ∣ ∑ d ∈ (u * p ^ e).divisors, d
      rw [(hpu.pow_right e).sum_divisors_mul]
      exact hsigma.trans (dvd_mul_right _ _)
    · exact h2u.trans (by dsimp [u']; rw [← Nat.mul_assoc]; exact dvd_mul_right _ _)

theorem cover_fresh_tail {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshIntervalBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private def properSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

private theorem sumDivisors_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    (∑ d ∈ (u * q ^ a).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1), q ^ j := by
  rw [((hq.coprime_iff_not_dvd.mpr hqu).symm.pow_right a).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hq]

private theorem properSum_fresh_pow_step {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    properSum (u * q ^ (a + 1)) = properSum (u * q ^ a) + q ^ (a + 1) * properSum u +
      u * q ^ a := by
  have h := calc
    (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
        (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1 + 1), q ^ j :=
      sumDivisors_fresh_pow hq hqu (a + 1)
    _ = (∑ d ∈ (u * q ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * q ^ (a + 1) := by
      rw [sum_range_succ, Nat.mul_add, sumDivisors_fresh_pow hq hqu a]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  unfold properSum
  omega

private theorem properSum_scale_le_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) : q * properSum (u * q ^ a) ≤ properSum (u * q ^ (a + 1)) := by
  have h : (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
      q * (∑ d ∈ (u * q ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_fresh_pow hq hqu (a + 1), sumDivisors_fresh_pow hq hqu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hscale : u * q ^ (a + 1) = q * (u * q ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hscale]
  unfold properSum
  omega

private theorem cover_raise_fresh_pow_alternate {u q a C G : ℕ} {ds : List ℕ}
    (hu : 1 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors.erase 1) (hgap : PrefixGapBound (G + 1) ds) :
    let m := u * q ^ a
    let v := q ^ (a + 1)
    let T := properSum m
    Covered m.properDivisors C (T - C) →
      v + 2 * C ≤ T + 1 →
      m + 2 * C ≤ T + v + 1 →
      v * G + 2 * C ≤ T + m + 1 →
      Covered (u * q ^ (a + 1)).properDivisors C (properSum (u * q ^ (a + 1)) - C) := by
  intro m v T hcover hfirst hsecond hthird
  let n := u * q ^ (a + 1)
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hq.pos _
  have hm : 0 < m := Nat.mul_pos (Nat.zero_lt_one.trans hu) (pow_pos hq.pos _)
  have hn : n = m * q := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro h
    apply hqu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm q, mul_comm u] using h
  have hvm : v ≠ m := fun he => hvnot (he ▸ dvd_rfl)
  have hvfresh : v ∉ m.properDivisors := fun h => hvnot (Nat.mem_properDivisors.mp h).1
  have hmfresh : m ∉ insert v m.properDivisors := by
    intro h
    rcases Finset.mem_insert.mp h with he | hm'
    · exact hvm he.symm
    · exact Nat.self_notMem_properDivisors hm'
  have hcover₁ := subsetSumIntervalInsert hvfresh hcover (by omega : C + v ≤ T - C + 1)
  have hcover₂ := subsetSumIntervalInsert hmfresh hcover₁ (by omega : C + m ≤ T - C + v + 1)
  have hinterval : Covered (insert m (insert v m.properDivisors)) C (T + v + m - C) := by
    rwa [show T + v + m - C = T - C + v + m by omega]
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, e ≠ 1 ∧ d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have hei := Finset.mem_erase.mp (hds ▸ List.mem_toFinset.mpr he)
    exact ⟨e, hei.2, hei.1, heq.symm⟩
  have hdisjoint : Disjoint (insert m (insert v m.properDivisors)) ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, he, rfl⟩ := hval hd'
    rcases Finset.mem_insert.mp hd with hm' | hd
    · exact hvnot ⟨e, hm'.symm⟩
    rcases Finset.mem_insert.mp hd with hv' | hd
    · apply he
      apply mul_left_cancel₀ hv.ne'
      simpa only [mul_one] using hv'
    · exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hwidth : v * (G + 1) + 2 * C ≤ T + v + m + 1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hfinal := cover_of_fresh_prefixGapBound hinterval hws hdisjoint (hgap.scale v) hwidth
  have hsub : insert m (insert v m.properDivisors) ∪ ws.toFinset ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m q
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
      rcases Finset.mem_insert.mp hd with rfl | hd
      · refine Nat.mem_properDivisors.mpr ⟨dvd_mul_left v u, ?_⟩
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hu hv
      · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨hdvd.trans hmdvd, hlt.trans hmlt⟩
    · obtain ⟨e, he, _, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu⟩
  have hsum : ds.sum + 1 = properSum u := by
    rw [← sum_toFinset_of_nodup hnd, hds]
    exact Finset.sum_erase_add _ (fun d => d) hone
  have hscaled : ws.sum = v * ds.sum := by
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have htotal : properSum n = T + v + m + ws.sum := by
    rw [show properSum n = T + v * properSum u + m from properSum_fresh_pow_step hq hqu a,
      ← hsum, hscaled, Nat.mul_add, Nat.mul_one]
    ac_rfl
  change Covered n.properDivisors C (properSum n - C)
  rw [htotal]
  exact cover_mono hsub hfinal

theorem cover_coprime_prime_power_alternate {u q C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hC : 0 < C)
    (hgap : GapUpTo u G) :
    let T := ∑ d ∈ u.properDivisors, d
    Covered u.properDivisors C (T - C) →
    q + 2 * C ≤ T + 1 →
    u + 2 * C ≤ T + q + 1 →
    q * G + 2 * C ≤ T + u + 1 →
    ∀ a : ℕ, Covered (u * q ^ a).properDivisors C ((∑ d ∈ (u * q ^ a).properDivisors, d) - C) := by
  intro T hcover hfirst hsecond hthird
  have hu' : 1 < u := by
    by_contra! h
    have he : u = 1 := by omega
    have hT : T = 0 := by simp [T, he]
    have hp := hq.one_lt
    omega
  let ds := (u.properDivisors.erase 1).sort
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu'⟩
  have hs : u.properDivisors.sort = 1 :: ds := by
    calc
      _ = (insert 1 (u.properDivisors.erase 1)).sort := by rw [Finset.insert_erase hone]
      _ = _ := by
        apply Finset.sort_insert (· ≤ ·)
        · intro d hd
          have hdiv := (Nat.mem_properDivisors.mp ((Finset.mem_erase.mp hd).2)).1
          exact Nat.pos_of_dvd_of_pos hdiv hu
        · simp
  have hds : ds.toFinset = u.properDivisors.erase 1 := Finset.sort_toFinset _ _
  have hrest : PrefixGapBound (G + 1) ds := by
    have hg := hgap.prefixGapBound_sort
    rw [hs] at hg
    exact hg.2
  let M (a : ℕ) := u * q ^ a
  let V (a : ℕ) := q ^ (a + 1)
  let S (a : ℕ) := properSum (M a)
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) : q * x + 2 * C ≤ q * y + 1 := by
    have hm := Nat.mul_le_mul_left q (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hq.pos
    omega
  have hall (a : ℕ) : Covered (M a).properDivisors C (S a - C) ∧
      V a + 2 * C ≤ S a + 1 ∧ M a + 2 * C ≤ S a + V a + 1 ∧
      V a * G + 2 * C ≤ S a + M a + 1 := by
    induction a with
    | zero => simpa [M, V, S, properSum, T] using ⟨hcover, hfirst, hsecond, hthird⟩
    | succ a ih =>
      obtain ⟨hc, h₁, h₂, h₃⟩ := ih
      have hm : M (a + 1) = q * M a := by unfold M; rw [pow_succ]; ac_rfl
      have hv : V (a + 1) = q * V a := by simp only [V, pow_succ']
      have hs : q * S a ≤ S (a + 1) := properSum_scale_le_fresh_pow hq hqu a
      refine ⟨cover_raise_fresh_pow_alternate (a := a) hu' hq hqu
          (Finset.sort_nodup _ _) hds hrest hc h₁ h₂ h₃, ?_, ?_, ?_⟩
      · rw [hv]
        exact (hpush h₁).trans (Nat.add_le_add_right hs 1)
      · rw [hm, hv]
        have hh := hpush h₂
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
      · rw [hv, mul_assoc, hm]
        have hh := hpush h₃
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
  intro a
  exact (hall a).1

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
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hb).mp (le_trans (Nat.le_add_right _ _) h)
  have hbase : c ≤ (b - a) * base := by
    have he := congrArg (· * base) (Nat.sub_add_cancel hab)
    rw [Nat.add_mul] at he
    omega
  have hnew := hbase.trans (Nat.mul_le_mul_left _ hu)
  have he := congrArg (· * u) (Nat.sub_add_cancel hab)
  rw [Nat.add_mul] at he
  omega

theorem FreshTwoCaseBudget.alternatives {base u T P r C G M p : ℕ}
    (h : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPp : P ≤ p) (hT : T < u)
    (hM : M ∣ u - T) (hprime : (u - T) * p < 2 * r * u)
    (hratio : (P - 2 * r) * u < P * T) :
    (p * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (p + 1) * T + 1) ∨
    (p + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ T + p + 1 ∧
      p * G + 2 * C ≤ T + u + 1) := by
  let k := 2 * C - 1
  let R := (P - 2 * r) * u
  have hPpos : 0 < P := by omega
  have hdelta : 0 < u - T := by omega
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle : M ≤ u - T := Nat.le_of_dvd hdelta hM
  have hMp : M * p ≤ 2 * r * u := ((Nat.mul_le_mul_right p hMle).trans_lt hprime).le
  have hk₂ : k + 1 = 2 * C := by dsimp [k]; omega
  change 2 * r * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r)) ∧
    base * P + k * P ≤ (P + 1) * (base * (P - 2 * r)) ∧
    2 * r * G * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r) + base * P) ∧
    2 * r * G * base + (G + 1) * (k * P) ≤ base * (P - 2 * r) at h
  have ha : 2 * r * (u * P) + M * (k * P) ≤ M * R := by
    have hx : (2 * r * P) * base + M * (k * P) ≤ (M * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hb : u * P + k * P ≤ (P + 1) * R := by
    have hx : P * base + k * P ≤ ((P + 1) * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hc : 2 * r * G * (u * P) + M * (k * P) ≤ M * (R + P * u) := by
    have hx : (2 * r * G * P) * base + M * (k * P) ≤
        (M * (P - 2 * r + P)) * base := by
      simp only [Nat.mul_add, Nat.add_mul]
      simpa only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.2.1
    have hv := affine_mul_mono hbase hle hx
    simpa only [R, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hv
  have hd : 2 * r * G * u + (G + 1) * (k * P) ≤ R := by
    apply affine_mul_mono hbase hle
    simpa only [Nat.mul_comm (P - 2 * r) base] using h.2.2.2
  have hR : R ≤ P * T := hratio.le
  have hqk : p + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
    calc
      (p + k) * (M * P) = (M * p) * P + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
      _ ≤ 2 * r * (u * P) + M * (k * P) := by
        simpa only [Nat.mul_assoc] using Nat.add_le_add_right (Nat.mul_le_mul_right P hMp) _
      _ ≤ M * R := ha
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left M hR
  have hlast : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hPpos).mp
    rw [Nat.add_mul]
    calc
      _ ≤ (P + 1) * R := hb
      _ ≤ (P + 1) * (P * T) := Nat.mul_le_mul_left _ hR
      _ ≤ (p + 1) * T * P := by
        have hm := Nat.mul_le_mul_right (P * T) (Nat.succ_le_succ hPp)
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
  by_cases hsmall : p * G + k ≤ T
  · left
    omega
  · right
    have hscaled : p * G + k ≤ T + u := by
      apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
      calc
        (p * G + k) * (M * P) = (M * p) * (G * P) + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
        _ ≤ 2 * r * G * (u * P) + M * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right (Nat.mul_le_mul_right (G * P) hMp) _
        _ ≤ M * (R + P * u) := hc
        _ ≤ (T + u) * (M * P) := by
          simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.mul_le_mul_left M (Nat.add_le_add_right hR (P * u))
    have hmiss : G * (u - T + k) + k ≤ T := by
      apply (Nat.mul_le_mul_right_iff hPpos).mp
      have huT : (u - T) * P + T * P = u * P := by rw [← Nat.add_mul, Nat.sub_add_cancel hT.le]
      have hd₀ : P * u - T * P ≤ 2 * r * u := by
        have hsum : R + 2 * r * u = P * u := by
          unfold R
          rw [← Nat.add_mul, Nat.sub_add_cancel hP.le]
        have hRT : R ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
        exact Nat.sub_le_iff_le_add.mpr (by
          rw [← hsum, Nat.add_comm]
          exact Nat.add_le_add_left hRT _)
      have he := Nat.mul_le_mul_left G hd₀
      have hd₁ : (u - T) * P = P * u - T * P := by
        rw [Nat.mul_comm P u]
        omega
      rw [← hd₁] at he
      calc
        _ = G * ((u - T) * P) + (G + 1) * (k * P) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          ac_rfl
        _ ≤ 2 * r * G * u + (G + 1) * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right he ((G + 1) * (k * P))
        _ ≤ R := hd
        _ ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
    have hwide : u - T + k < p := by
      by_contra! hm
      have hx := Nat.mul_le_mul_right G hm
      rw [Nat.mul_comm (u - T + k) G] at hx
      omega
    exact ⟨by omega, by omega, by omega⟩

open Finset

theorem FreshTwoCaseBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  have hsum : (∑ d ∈ u.divisors, d) = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hdeficiency : 2 * u - (∑ d ∈ u.divisors, d) = u - T := by rw [hsum]; omega
  obtain ⟨hprime, hratio⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  rw [hdeficiency] at hprime hM
  obtain ⟨hw, hlast⟩ | ⟨hfirst, hsecond, hthird⟩ :=
    hbudget.alternatives hbase hle hC hP hPt hdef hM hprime hratio
  · have hstep := cover_raise_coprime_prime_power_add (a := 0) (hbase.trans_le hle) hp hpu hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hstep
    apply hstep hcover hw _ a
    change u + 2 * C ≤ T + p * T + 1
    calc
      _ ≤ (p + 1) * T + 1 := hlast
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
  · exact cover_coprime_prime_power_alternate (hbase.trans_le hle) hp hpu hC hgap
      hcover hfirst hsecond hthird a

theorem cover_fresh_tail_of_twoCaseBudget {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshTwoCaseBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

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

theorem headRange_of_valid_core {ss : List Slot} {first stop : ℕ}
    (h : PrimeCoordinates (ss.map Slot.minimum) → HeadRangeClosed ss 0 first stop) :
    HeadRangeClosed ss 0 first stop := by
  intro q hlo hhi hp ho xs ys hmatch hvalid hw hproper
  have hc := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hpref : PrimeCoordinates (ss.map Slot.minimum) := by
    change PrimeCoordinates ((ss ++ [(⟨q, 1, false⟩ : Slot)]).map Slot.minimum) at hc
    rw [List.map_append] at hc
    exact primeCoordinates_left hc
  exact h hpref q hlo hhi hp ho xs ys hmatch hvalid hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def paletteModulus (b : Box) : ℕ :=
  Nat.gcd (2 * number b.minimum)
    ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

theorem fixedPowerSum_prod_dvd {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) :
    ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod ∣ divisorSum xs := by
  induction hfit with
  | nil => simp [divisorSum]
  | @cons s x ss xs hs _ ih =>
    cases hf : s.fixed
    · simpa [List.filter_cons, hf, divisorSum] using
        dvd_mul_of_dvd_right ih (powerSum x.1 x.2)
    · have hsum : powerSum s.prime s.exponent = powerSum x.1 x.2 := by
        rw [hs.2.1, hs.2.2.2 hf]
      simpa [List.filter_cons, hf, hsum, divisorSum] using
        Nat.mul_dvd_mul (dvd_rfl : powerSum x.1 x.2 ∣ powerSum x.1 x.2) ih

theorem paletteModulus_dvd_append {b : Box} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits b.slots xs) (tail : Coordinates) :
    paletteModulus b ∣ 2 * number (xs ++ tail) ∧
      paletteModulus b ∣ divisorSum (xs ++ tail) := by
  constructor
  · have hmin : number b.minimum ∣ number xs := minimum_dvd hfit
    have hg : paletteModulus b ∣ 2 * number b.minimum := Nat.gcd_dvd_left _ _
    rw [number_append]
    exact hg.trans (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left hmin _))
  · have hg : paletteModulus b ∣
        ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod :=
      Nat.gcd_dvd_right _ _
    rw [divisorSum_append]
    exact dvd_mul_of_dvd_left (hg.trans (fixedPowerSum_prod_dvd hfit)) _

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
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem coprime_coordinate_concat {xs ys : Coordinates} (hv : PrimeCoordinates (xs ++ ys)) :
    (number xs).Coprime (number ys) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have hy' := hv.1 y (List.mem_append_right _ hy)
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  exact coprime_coordinateProduct hy'
    (primeCoordinates_left hv).1 (fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx y hy).ne.symm)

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
    b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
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
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkAt useAlternate b M G data = true) :
    ∀ xs ys, b.Matches xs ys → Q xs → PrimeCoordinates (xs ++ ys) →
      (number (xs ++ ys)).Weird → (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) →
      False := by
  intro xs ys hmatch hQ hv hw hprim
  have hxs := primeCoordinates_left hv
  have hys : PrimeCoordinates ys :=
    ⟨fun y hy => hv.1 y (List.mem_append_right _ hy), (List.pairwise_append.mp hv.2).2.1⟩
  have hbase := minimum_valid hmatch.1 hxs
  let n := number b.minimum
  let C := data.low
  let u := number xs
  simp only [paletteBudgetsOkAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hlow, hmod⟩, hc, hg, hcn, hcT⟩, hslots⟩, htail⟩ := hok
  obtain ⟨hcert, hsnd, hseedsub⟩ := hdata hbase
  have hbaseT := properSum_of_validCoordinates hbase
  have hfixedLow : DenseLowSums n.properDivisors C G := (lowDensityOk_sound hsnd hlow).mono hseedsub
  have hfixedMod : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x := by
    intro x hx hdx
    obtain ⟨t, ht, hs⟩ := lowModulusOk_sound hsnd hmod x hx hdx
    exact ⟨t, ht.trans hseedsub, hs⟩
  have hn : 0 < n := number_pos hbase.1
  have hu : 0 < u := number_pos hxs.1
  obtain ⟨k, hk, heq, hprimes⟩ := number_of_fits_mul hmatch.1
  have heq' : u = n * k := heq
  have hnU : n ∣ u := ⟨k, heq'⟩
  have hNle : n ≤ u := Nat.le_of_dvd hu hnU
  have hsub := properDivisors_subset_of_dvd hu hnU
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ k) :
      q ∣ n ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hbase hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    have hnumber' : n = number rest * q ^ s.exponent := hnumber
    have hc : ordCompl[q] n = number rest := by
      rw [hnumber', Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · have hdvd : q ^ s.exponent ∣ n := by
        rw [hnumber']
        exact dvd_mul_left _ _
      exact (dvd_pow_self q he.ne').trans hdvd
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hpreCover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [heq']
    exact cover_mul_existing_prime_factors hn hk hg (hbaseT.symm ▸ hcT)
      (hbaseT.symm ▸ hcert) hfixedLow hcofactor
  rw [number_append] at hw hprim
  have hfull : Covered (u * number ys).properDivisors C
      ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
    rcases htail with hzero | ⟨hf, hb⟩
    · have he : ys = [] := List.length_eq_zero_iff.mp (hmatch.2.2.trans hzero)
      simpa [he, number] using hpreCover
    · have hmd := hM hmatch.1 hQ []
      simp only [List.append_nil] at hmd
      have hsigma : M ∣ ∑ d ∈ u.divisors, d := by rw [← divisorSum_eq hxs]; exact hmd.2
      have hct := (hbaseT.symm ▸ hcT).trans (sum_le_sum_of_subset hsub)
      rcases hb with hb | ⟨_, hb⟩
      · exact cover_fresh_tail hn hNle hc hg hf hb hys hmatch.2.1 hmatch.2.2.le
          (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1 hct (hfixedLow.mono hsub) hpreCover
      · exact cover_fresh_tail_of_twoCaseBudget hn hNle hc hg hf hb hys hmatch.2.1
          hmatch.2.2.le (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1
          hct (hfixedLow.mono hsub) hpreCover
  have hmul : n ∣ u * number ys := hnU.trans (dvd_mul_right _ _)
  have hfullSub := properDivisors_subset_of_dvd hw.1.pos hmul
  have hs : divisorSum (xs ++ ys) = ∑ d ∈ (u * number ys).divisors, d := by
    rw [divisorSum_eq hv, number_append]
  have hm := hM hmatch.1 hQ ys
  rw [number_append, hs] at hm
  apply hw.2
  apply pseudoperfect_of_central_and_modulus hw.1
    (hcn.trans (Nat.le_of_dvd hw.1.pos hmul)) hfull _ hm.1 hm.2
  intro x hx hdx
  obtain ⟨t, ht, hs⟩ := hfixedMod x hx hdx
  exact ⟨t, ht.trans hfullSub, hs⟩

theorem paletteBudgetsOkWith_closes {useAlternate : Bool} {b : Box} {G : ℕ} {data : CentralCoverData}
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkWith useAlternate b G data = true) : b.Closed := by
  intro xs ys hm hv hw hp
  exact paletteBudgetsOkAt_excludes (Q := fun _ => True)
    (fun hfit _ ys => paletteModulus_dvd_append hfit ys) hdata hok xs ys hm trivial hv hw hp

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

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
    (hCT : 2 * C ≤ ∑ d ∈ (number pre).properDivisors, d)
    (hlow : DenseLowSums (number pre).properDivisors C G)
    (hcovered : Covered (number pre).properDivisors C
      ((∑ d ∈ (number pre).properDivisors, d) - C))
    (hok : knownTailLiftOk C G pre ys = true) :
    Covered (number (pre ++ ys)).properDivisors C
      ((∑ d ∈ (number (pre ++ ys)).properDivisors, d) - C) := by
  induction ys generalizing pre with
  | nil => simpa only [List.append_nil] using hcovered
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    let m := number pre
    let T := ∑ d ∈ m.properDivisors, d
    let new := pre ++ [(p, e)]
    have hpre := primeCoordinates_left hv
    have hm : 0 < m := number_pos hpre.1
    have hp : p.Prime := hv.1 (p, e) (List.mem_append_right _ (by simp))
    have hnot : ¬ p ∣ m := by
      apply hp.coprime_iff_not_dvd.mp
      exact coprime_coordinateProduct hp hpre.1 fun x hx =>
        ((List.pairwise_append.mp hv.2).2.2 x hx (p, e) (by simp)).ne.symm
    have hT : T = divisorSum pre - m := properSum_of_validCoordinates hpre
    simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hm hp hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG hCT hcovered hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hs : p * G + 2 * C ≤ T + 1 := by rw [hT]; exact hok.1.1
    have hl : m + 2 * C ≤ T + p * T + 1 := by
      rw [hT]
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * _)] using hok.1.2
    have heq : number new = m * p ^ e := by
      rw [number_append, number_cons, show number [] = 1 from rfl, Nat.mul_one]
    have hv' : PrimeCoordinates (new ++ ys) := by
      simpa only [new, List.append_assoc, List.singleton_append] using hv
    have hm' : 0 < number new := number_pos (primeCoordinates_left hv').1
    have hsub := properDivisors_subset_of_dvd hm' (heq.symm ▸ dvd_mul_right m (p ^ e))
    have hnew := ih hv' (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub)
      (heq.symm ▸ hlift hcovered hs hl e) hok.2
    simpa only [new, List.append_assoc, List.singleton_append] using hnew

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
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

theorem prefixPaletteOkWith_closes {useAlternate : Bool} {b : Box} {G k : ℕ}
    (hok : prefixPaletteOkWith useAlternate b G k = true) : b.Closed := by
  simp only [prefixPaletteOkWith, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkWith_closes _ hbudget
  intro hv
  have hstats := hbudget
  simp only [paletteBudgetsOkWith, paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
  exact prefixCoverFromData hv hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1 hstats.1.1.1.1 htail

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
    (hok : prefixSweepOk b first stop G k h shift = true) : HeadRangeClosed b.slots 0 first stop := by
  simp only [prefixSweepOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hdense⟩, htail⟩, hwidth, hC, hG, hs, hh, hshift, hfirst, hstop⟩ := hok
  apply headRange_of_valid_core
  intro hv
  have hcover := (prefixCoverFromData hv hdata hwidth hC hG hdense htail).1
  exact headRange_squarefree rfl rfl hs hh hshift hcover hfirst hstop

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
  obtain ⟨⟨⟨hdiv, hshift⟩, hbudget⟩, hbits⟩ := h
  obtain ⟨hnd, hsub⟩ := divisorListOk_sound hdiv
  obtain ⟨hseed, hpicks, hd⟩ := List.nodup_append.mp hnd
  obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hseed hbits
  have htdiv : t ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (ht hdmem))))
  have hpdiv : picks.toFinset ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hdmem)))
  have hdisj : Disjoint t picks.toFinset := by
    refine Finset.disjoint_left.mpr (fun d hdt hdp => ?_)
    exact hd d (List.mem_toFinset.mp (ht hdt)) d (List.mem_toFinset.mp hdp) rfl
  let u := t ∪ picks.toFinset
  have hudiv : u ⊆ (number b.minimum).properDivisors := union_subset htdiv hpdiv
  have husum : ∑ d ∈ u, d = (∑ d ∈ t, d) + picks.sum := by
    dsimp [u]
    rw [sum_union hdisj, sum_toFinset_of_nodup hpicks]
  have close (v : Finset ℕ) (hv : v ⊆ (number b.minimum).properDivisors)
      (hs : divisorSum b.minimum = 2 * number b.minimum + ∑ d ∈ v, d) : b.Closed := by
    apply close_minimum_witness (ds := v.toList) (Finset.nodup_toList v)
    · intro d hm
      exact Nat.mem_properDivisors.mp (hv (Finset.mem_toList.mp hm))
    · simpa only [Finset.sum_toList] using hs
  rcases hshift with rfl | ⟨hproper, hnot⟩
  · apply close u hudiv
    omega
  · have hnot' : shift ∉ u := by
      intro hm
      have havoid : shift ∉ seed ++ picks := by simpa using hnot
      rcases Finset.mem_union.mp hm with htm | hpm
      · exact havoid (List.mem_append_left _ (List.mem_toFinset.mp (ht htm)))
      · exact havoid (List.mem_append_right _ (List.mem_toFinset.mp hpm))
    apply close (insert shift u) (insert_subset (Nat.mem_properDivisors.mpr hproper) hudiv)
    rw [sum_insert hnot']
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def pivotPosition (xs : Coordinates) : ℕ :=
  ((xs.zipIdx).foldl (fun (largest, best) ((_, e), i) =>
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
    obtain ⟨⟨tag, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨⟨ranks, rest'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    generalize hok : guidedBitPointOk b (tag / 8) _ ranks = ok at h
    cases ok
    · contradiction
    · exact pointBitsOk_closes (by simpa only [guidedBitPointOk] using hok)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def rankedBoundedPoint : PointReplay :=
  PointReplay.ofDivisors fun b data => do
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

private def decodeBoundedSweepAction : SweepReader := fun b first _ data =>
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
  obtain ⟨⟨params, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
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
    obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨⟨k, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact prefixPaletteOkWith_closes ‹_›
      · contradiction

inductive ClosedBelowCuts (B : ℕ) : List Box → Prop
  | nil : ClosedBelowCuts B []
  | cons {b : Box} {bs : List Box} :
      b.ClosedBelow B → ClosedBelowCuts B bs → ClosedBelowCuts B (b :: bs)

theorem ClosedBelowCuts.closedOfMem {B : ℕ} {cuts : List Box} (hcuts : ClosedBelowCuts B cuts)
    {b : Box} (hb : b ∈ cuts) : b.ClosedBelow B := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

def checkBoundedBlockWithPruning (oddSplit : OddSplitReplay) (fast : Bool) (B : ℕ)
    (prune : BoundedBranchPruning B) (fuel : ℕ) (b : Box) (cuts : List Box) (count value : ℕ) : Bool :=
  match expandPackedTokens count (bytesFromNat count value) 0 0 with
  | none => false
  | some data =>
    match replayWithSizeLimit true fast B boundedPoint boundedSweep prune oddSplit
        (fun q => cuts.any (boxEqual q)) fuel b data with
    | some [] => true
    | _ => false

theorem checkBoundedBlockWithPruning_closes {oddSplit : OddSplitReplay} {fast : Bool} {B : ℕ}
    {prune : BoundedBranchPruning B} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkBoundedBlockWithPruning oddSplit fast B prune fuel b cuts count value = true) :
    b.ClosedBelow B := by
  unfold checkBoundedBlockWithPruning at h
  split at h
  · contradiction
  · split at h
    · apply replayWithSizeLimit_closes _ hlo hodd ‹_›
      intro q hq
      obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
      exact (boxEqual_iff_eq q c).mp he ▸ hcuts.closedOfMem hc
    · contradiction

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem primeSucc_dvd_powerSum_of_odd (p : ℕ) {e : ℕ} (he : Odd e) :
    p + 1 ∣ powerSum p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => simp [powerSum, Nat.add_comm]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, powerSum, powerSum]
    rw [Nat.add_assoc]
    apply Nat.dvd_add ih
    have heq : 2 * k + 2 + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [heq, pow_succ p (2 * k + 1 + 1)]
    have hs : p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1) * p =
        p ^ (2 * k + 1 + 1) * (p + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hs]
    exact dvd_mul_left _ _

private def fixedSigma (ss : List Slot) : ℕ :=
  ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

private theorem oddSlot_product_dvd {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits ss xs)
    (hi : ss[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2) :
    fixedSigma ss * (s.prime + 1) ∣ divisorSum xs := by
  induction hfit generalizing i with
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
      have htail : fixedSigma ts ∣ divisorSum ys := fixedPowerSum_prod_dvd ‹_›
      simpa only [fixedSigma, List.filter_cons, hopen, Bool.false_eq_true, if_false, divisorSum,
        List.map_cons, List.prod_cons, Nat.mul_comm] using Nat.mul_dvd_mul hd htail
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi hx
      have hd := ih hi hx
      cases htFixed : t.fixed
      · simpa only [fixedSigma, List.filter_cons, htFixed, Bool.false_eq_true, if_false, divisorSum,
          List.map_cons, List.prod_cons] using dvd_mul_of_dvd_right hd (powerSum y.1 y.2)
      · have heq : powerSum t.prime t.exponent = powerSum y.1 y.2 := by
          rw [ht.2.1, ht.2.2.2 htFixed]
        simpa only [fixedSigma, List.filter_cons, htFixed, if_true, divisorSum, List.map_cons,
          List.prod_cons, heq, Nat.mul_assoc] using
          Nat.mul_dvd_mul_left (powerSum y.1 y.2) hd

def oddSlotModulus (b : Box) (s : Slot) : ℕ :=
  Nat.gcd (2 * number b.minimum) (fixedSigma b.slots * (s.prime + 1))

theorem oddSlotModulus_dvd_append {b : Box} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits b.slots xs)
    (hi : b.slots[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2)
    (tail : Coordinates) :
    oddSlotModulus b s ∣ 2 * number (xs ++ tail) ∧ oddSlotModulus b s ∣ divisorSum (xs ++ tail) := by
  constructor
  · rw [number_append]
    exact (Nat.gcd_dvd_left _ _).trans
      (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left (minimum_dvd hfit) _))
  · rw [divisorSum_append]
    exact dvd_mul_of_dvd_left
      ((Nat.gcd_dvd_right _ _).trans (oddSlot_product_dvd hfit hi hx hopen he)) _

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
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false) (hok : oddPrefixPaletteOk b s G k = true)
    {xs ys : Coordinates} {x : ℕ × ℕ}
    (hmatch : b.Matches xs ys) (hx : xs[i]? = some x) (he : Odd x.2)
    (hv : PrimeCoordinates (xs ++ ys)) (hw : (number (xs ++ ys)).Weird)
    (hproper : ∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) : False := by
  simp only [oddPrefixPaletteOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkAt_excludes
    (Q := fun cs => ∃ x, cs[i]? = some x ∧ Odd x.2) _ _ hbudget xs ys hmatch ⟨x, hx, he⟩
    hv hw hproper
  · rintro cs hfit ⟨y, hy, hyodd⟩ ts
    exact oddSlotModulus_dvd_append hfit hi hy hopen hyodd ts
  · intro hvalid
    have hstats := hbudget
    simp only [paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
    exact prefixCoverFromData hvalid hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1
      hstats.1.1.1.1 htail

private theorem forall₂_slot_at {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (hfit : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) :
    ∃ x, xs[i]? = some x ∧ s.Fits x ∧
      ∀ t : Slot, t.Fits x → List.Forall₂ Slot.Fits (ss.set i t) xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hf rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      exact ⟨x, rfl, hf, fun v hv => .cons hv rest⟩
    | succ i =>
      obtain ⟨y, hy, hfy, hreplace⟩ := ih hi
      exact ⟨y, hy, hfy, fun v hv => .cons hf (hreplace v hv)⟩

theorem closeBelow_of_oddSlotSplit {b : Box} {B i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false)
    (hok : oddPrefixPaletteOk b s G k = true)
    (hfixed : Even s.exponent →
      ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (hraise : let step := if Even s.exponent then 2 else 1
      ({b with slots := b.slots.set i {s with exponent := s.exponent + step}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw hproper
  obtain ⟨x, hx, hfit, hreplace⟩ := forall₂_slot_at hmatch.1 hi
  obtain heven | hodd := Nat.even_or_odd x.2
  · have hmin := hfit.2.2.1
    by_cases hs : Even s.exponent
    · by_cases heq : s.exponent = x.2
      · exact hfixed hs xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, hmin, fun _ => heq⟩, hmatch.2⟩ hv hsize hw hproper
      · have hstep : s.exponent + 2 ≤ x.2 := by
          obtain ⟨a, ha⟩ := hs
          obtain ⟨c, hc⟩ := heven
          omega
        exact hraise xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
            hmatch.2⟩ hv hsize hw hproper
    · have hstep : s.exponent + 1 ≤ x.2 := by
        have hne : s.exponent ≠ x.2 := fun heq => hs (heq.symm ▸ heven)
        omega
      exact hraise xs ys
        ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
          hmatch.2⟩ hv hsize hw hproper
  · exact oddPrefixPaletteOk_excludes hi hopen hok hmatch hx hodd hv hw hproper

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
    obtain ⟨⟨tag, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨s', hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · have hgood : (!s'.fixed && oddPrefixPaletteOk b s' G k) = true := by assumption
        have ⟨he, htail⟩ := Prod.mk.inj (Option.some.inj h)
        have ⟨hi, hval⟩ := Prod.mk.inj (Option.some.inj he)
        subst i
        subst s
        obtain ⟨hopen, hcheck⟩ := Bool.and_eq_true_iff.mp hgood
        exact closeBelow_of_oddSlotSplit hs (by simpa using hopen) hcheck
      · contradiction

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
  have gL : 0 ≤ g*L := mul_nonneg (by omega) (by omega)
  have gg : 0 ≤ g*g := mul_self_nonneg g
  have g1L : 0 ≤ (g-1)*L := mul_nonneg (by omega) (by omega)
  have pbound : 5*L ≤ P := by nlinarith only [big,hg,hL,gg,g1L]
  have dpos : 0 ≤ D := by omega
  have dlt : D < P := by nlinarith only [excess,low,hL,mul_nonneg (show 0 ≤ q-3 by omega) dpos]
  by_cases small : g*q ≤ P-2*L+1
  · left
    refine ⟨small,?_⟩
    have t := mul_le_mul_of_nonneg_right hq (show 0 ≤ P by omega)
    nlinarith only [t,dlt,pbound,hL]
  · have dcap : D < 8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ q-1 by omega)
      have w := mul_nonneg (show 0 ≤ g by omega) (show 0 ≤ q-2 by omega)
      nlinarith only [small,k,w,excess,low,pbound,hL]
    have bigq : 2*L+8*g+8 < q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ g by omega)
      nlinarith only [k,small,big,gg,gL,hg]
    by_cases overlap : q ≤ P-2*L+1
    · right; left
      have h := mul_nonneg dpos (show 0 ≤ q-1 by omega)
      exact ⟨overlap,by omega,by linarith only [excess,h,hD,bigq,hg,hL]⟩
    · right; right
      have k := mul_le_mul_of_nonneg_left hD (show 0 ≤ q-1 by omega)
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
  have a := mul_le_mul_of_nonneg_right three (show 0≤q-2 by omega)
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
  have gL := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
  have gg := mul_self_nonneg g
  have pl : 6*L≤P := by nlinarith only [big,hg,gL,gg]
  have pd : D<2*P := by nlinarith only [low,mul_nonneg (show 0≤D by omega) (show 0≤q-3 by omega)]
  obtain ⟨_,qw⟩ := repeated_bounds hD hq pl low high (nondivisor hD low high)
  by_cases small : g*q≤P-2*L+1
  · left
    have covers := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
    exact ⟨small, by omega, by omega⟩
  · right
    have largeQ : 2*L+8*g+8<q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0≤g by omega)
      nlinarith only [k,small,big,gg,gL,hg,hL]
    have dcap : D<8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_right h (show 0≤q-2 by omega)
      have w := mul_nonneg (show 0≤g by omega) (show 0≤q-4 by omega)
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
    have x := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (show 0 ≤ q by omega) (j+1)) h
    omega
  have one := next 0
  rw [base] at one
  have qNonneg : 0≤q := by omega
  have neg := mul_le_mul_of_nonneg_left (show E j ≤ -1 by omega) qNonneg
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
  have kp : k<T := Int.ediv_lt_of_lt_mul hr (by rw [mul_comm T r]; omega)
  obtain ⟨i,mem,lower,upper⟩ := gap k (Int.ediv_nonneg (by omega) (by omega)) kp
  have decomp := Int.emod_add_mul_ediv (x-L) r
  change (x-L)%r + r*k = x-L at decomp
  have remLo := Int.emod_nonneg (x-L) (by omega : r≠0)
  have remHi := Int.emod_lt_of_pos (x-L) hr
  have left := mul_le_mul_of_nonneg_left upper (le_of_lt hr)
  have right := mul_le_mul_of_nonneg_left (show k-g+1 ≤ i by omega) (le_of_lt hr)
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
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  have rest := sum_sdiff subset (f := fun x : ℕ => (x : ℤ))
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
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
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
    have inj : Function.Injective f := fun x y eq => Nat.eq_of_mul_eq_mul_left positive eq
    have subset : s ⊆ (q*m).properDivisors := by
      intro x hx
      have d := Nat.dvd_of_mem_divisors (hs hx)
      have dm := d.trans bm
      refine Nat.mem_properDivisors.mpr ⟨dm.trans (dvd_mul_left _ _),?_⟩
      exact lt_of_le_of_lt (Nat.le_of_dvd hm dm) (by simpa using Nat.mul_lt_mul_of_pos_right hq hm)
    have scaled : t.image f ⊆ (q*m).properDivisors := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨div,lt⟩ := Nat.mem_properDivisors.mp (ht hz)
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left q div,Nat.mul_lt_mul_of_pos_left lt positive⟩
    have separate : Disjoint s (t.image f) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx'
      exact hn ((dvd_mul_right q z).trans (Nat.dvd_of_mem_divisors (hs hx)))
    refine ⟨s ∪ t.image f,Finset.union_subset subset scaled,?_⟩
    rw [sum_union separate,sum_image (fun x _ y _ eq => inj eq),Finset.mul_sum]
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
      exact Finset.insert_subset_insert _ hs
    constructor
    · exact combine hm bm hn hq (hs.trans Nat.properDivisors_subset_divisors) ht
    · have nb : b ∉ s := fun h => Nat.self_notMem_properDivisors (hs h)
      simpa [sum_insert nb] using combine hm bm hn hq full ht
  have complement {n : ℕ} (hn : 0<n) {e : ℤ} (rep : represented n e)
      (total : (∑ x ∈ n.properDivisors, (x : ℤ)) = n+e) : ¬n.Weird := by
    obtain ⟨s,hs,h⟩ := rep
    rintro ⟨_,no⟩
    apply no (pseudoperfect_of_excess hn hs ?_)
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    push_cast
    linarith only [h,total]
  have sigma_split (n : ℕ) : (sigma 1 n : ℤ) = properTotal n + n := by
    rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp [properTotal]

  have excess_step {b q : ℕ} (prime : q.Prime) (cop : b.Coprime q) (j : ℕ) :
      excess (b*q^(j+1)) = q*excess (b*q^j)+(sigma 1 b : ℕ) := by
    have recurEq : sigma 1 (b*q^(j+1)) = q*sigma 1 (b*q^j)+sigma 1 b := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right (j+1)),
          isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right j),
          sigma_one_apply_prime_pow prime,sigma_one_apply_prime_pow prime,geom_sum_succ]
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
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q^(j+1)) (y+q*i) ∧ represented (b*q^(j+1)) (b+y+q*i) := by
      have divis : b ∣ b*q^j := dvd_mul_right _ _
      have pos : 0<b*q^j := by positivity
      obtain ⟨t,sub,ht⟩ := hi
      have inclusion : represented (b*q^j) i := by
        refine ⟨t,fun d hd => ?_,ht⟩
        obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (sub hd)
        exact Nat.mem_properDivisors.mpr ⟨dvd.trans divis,lt_of_lt_of_le lt (Nat.le_of_dvd pos divis)⟩
      have holds := layers pos divis (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt inclusion hy
      convert holds using 2 <;> ring
    have can : represented (b*q^(j+1)) (E (j+1)) := by
      rcases alt with ⟨wide,join,cap⟩|⟨wide,join,cap⟩
      · exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q^(j+1)) z) (P:=P) (T:=P) (b:=(b:ℤ))
          (by omega : (0:ℤ)<q) (by simpa only [mul_comm (q:ℤ) g] using wide) (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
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
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q) (y+q*i) ∧ represented (b*q) (b+y+q*i) := by
      simpa only [mul_comm q b] using layers bpos (dvd_refl _) (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt hi hy
    have can : represented (b*q) E := by
      rcases cases' with ⟨wide,join⟩|⟨wide,join,cap⟩|basic
      · have gb := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
        have gg := mul_self_nonneg g
        have pL : L≤P := by change _≤P at large; nlinarith only [large,gpos,lpos,gb,gg]
        have qP := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
        have prod := mul_nonneg (show 0≤D by exact le_trans (by decide : (0:ℤ)≤2) deficient) (show 0≤(q:ℤ)-1 by omega)
        exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q) z) (P:=P) (T:=P) (b:=(b:ℤ)) (by omega : (0:ℤ)<q)
          (by simpa only [mul_comm (q:ℤ) g] using wide)
          (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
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
        ⟨Nat.mul_dvd_mul_left b (pow_dvd_pow q hk.le),
         Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hk) (by omega)⟩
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
  rw [(hc.pow_right a).sum_divisors_mul, hs, Nat.sum_divisors_prime_pow hq] at he
  have h := congrArg (fun v : ℕ => (v : ℤ)) he
  push_cast at h
  have hg := geom_sum_mul (q : ℤ) (a + 1)
  rw [pow_succ] at hg
  linear_combination (q - 1 : ℤ) * h - (s : ℤ) * hg

theorem primePowerCompletionWindow {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s) (ha : 2 ≤ a) (helt : e < s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (s : ℤ) < (2 * m - s : ℤ) * q ∧ (2 * m - s : ℤ) * q < 2 * m := by
  have hi := primePowerCompletionIdentity hq hc hs he
  let Q : ℤ := q
  let S : ℤ := s
  let D : ℤ := 2 * m - S
  let H : ℤ := 2 * m - D * Q
  change H * Q ^ a = S + e * (Q - 1) at hi
  have hQ : 1 < Q := by dsimp [Q]; exact_mod_cast hq.one_lt
  have hE : (e : ℤ) < S := by dsimp [S]; exact_mod_cast helt
  have hS : 0 < S := by have := Int.natCast_nonneg e; omega
  have hH : 0 < H := by
    by_contra! h
    have ht := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg (by omega : 0 ≤ Q) a)
    have hh := mul_nonneg (Int.natCast_nonneg e) (by omega : 0 ≤ Q-1)
    omega
  have hpow : Q ^ 2 ≤ Q ^ a := pow_le_pow_right₀ (by omega) ha
  have hupper := mul_le_mul_of_nonneg_left hpow hH.le
  have heq := mul_lt_mul_of_pos_right hE (by omega : 0 < Q-1)
  have hl : H * Q * Q < S * Q := by nlinarith [hi, hupper, heq]
  have hl' : H * Q < S := lt_of_mul_lt_mul_right hl (by omega : 0 ≤ Q)
  change S < D * Q ∧ D * Q < 2 * m
  refine ⟨?_, by dsimp [H] at hH; omega⟩
  by_contra! h
  have hmul := mul_nonneg (sub_nonneg.mpr h) (by omega : 0 ≤ Q-1)
  dsimp [H, D] at hl' hmul
  nlinarith

end OddWeird

namespace OddWeirdSubproblems

open Finset

private theorem attained_below_of_prefixGap {ds : List ℕ} {G : ℕ}
    (hgap : PrefixGapBound G ds) (hG : 0 < G) (hnd : ds.Nodup) :
    ∀ k ≤ ds.sum, ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i := by
  induction ds using List.reverseRecOn with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst k
    exact ⟨0, by omega, le_rfl, ∅, by simp, by simp⟩
  | append_singleton ds d ih =>
    rw [List.nodup_append] at hnd
    have split {ws : List ℕ} {R : ℕ} (h : PrefixGapBound R (ws ++ [d])) :
        PrefixGapBound R ws ∧ d ≤ R + ws.sum := by
      induction ws generalizing R with
      | nil => exact ⟨trivial, by simpa [PrefixGapBound] using h.1⟩
      | cons a as ih =>
        obtain ⟨ha, hh⟩ := h
        obtain ⟨hg, hd⟩ := ih hh
        exact ⟨⟨ha, hg⟩, by simp only [List.sum_cons]; omega⟩
    obtain ⟨hp, hd⟩ := split hgap
    have old_subset : ds.toFinset ⊆ (ds ++ [d]).toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))
    intro k hk
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at hk
    by_cases hsmall : k ≤ ds.sum
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 k hsmall
      exact ⟨i, hg, hi, t, ht.trans old_subset, hs⟩
    by_cases hbefore : k < d
    · exact ⟨ds.sum, by omega, by omega, ds.toFinset, old_subset,
        sum_toFinset_of_nodup hnd.1⟩
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 (k - d) (by omega)
      have hnot : d ∉ t := by
        intro h
        exact hnd.2.2 d (List.mem_toFinset.mp (ht h)) d (by simp) rfl
      refine ⟨d + i, by omega, by omega, insert d t, ?_, ?_⟩
      · exact insert_subset (by simp) (ht.trans old_subset)
      · rw [sum_insert hnot, hs]

theorem attained_below_of_gapUpTo {n G k : ℕ}
    (hgap : GapUpTo n G) (hG : 0 < G) (hk : k ≤ ∑ d ∈ n.properDivisors, d) :
    ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum n.properDivisors i := by
  let ds := n.properDivisors.sort
  have hnd : ds.Nodup := Finset.sort_nodup _ _
  have hset : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  have hsum := sum_toFinset_of_nodup hnd
  rw [hset] at hsum
  have h : ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i :=
    attained_below_of_prefixGap hgap.prefixGapBound_sort hG hnd k (hsum ▸ hk)
  rwa [hset] at h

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
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
  rw [hc.sum_divisors_mul, primeSum, Nat.mul_add, Nat.mul_one] at he
  have hmul := Nat.sub_mul (2 * u) (∑ d ∈ u.divisors, d) p
  rw [Nat.mul_assoc] at hmul
  omega

theorem lastPrime_forced_of_small_excess {u p a E : ℕ} (hp : p.Prime)
    (hc : u.Coprime p) (ha : 2 ≤ a) (hdef : u.Deficient)
    (hE : E < ∑ d ∈ u.divisors, d)
    (he : (∑ d ∈ (u * p ^ a).divisors, d) = 2 * (u * p ^ a) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    p = (2 * u - 1) / D ∧
      (2 * u - D * p) * p ^ a = s + E * (p - 1) := by
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change p = (2 * u - 1) / D ∧ (2 * u - D * p) * p ^ a = s + E * (p - 1)
  have hss : s < 2 * u := by
    change (∑ d ∈ u.divisors, d) < 2 * u
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hdef
    omega
  have hd : (D : ℤ) = 2 * (u : ℤ) - s := by
    dsimp [D]
    push_cast [Nat.cast_sub hss.le]
    rfl
  obtain ⟨hl, hh⟩ := OddWeird.primePowerCompletionWindow hp hc (s := s) rfl ha hE he
  rw [← hd] at hl hh
  have hl' : s < D * p := by exact_mod_cast hl
  have hh' : D * p < 2 * u := by exact_mod_cast hh
  have hd' : D + s = 2 * u := Nat.sub_add_cancel hss.le
  constructor
  · symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p D]
      omega
  have iden := OddWeird.primePowerCompletionIdentity hp hc (s := s) rfl he
  rw [← hd] at iden
  have hmul : D * p ≤ 2 * u := hh'.le
  have hpre : 1 ≤ p := hp.one_lt.le
  exact_mod_cast (show ((2 * u - D * p : ℕ) : ℤ) * (p : ℤ)^a =
      (s : ℤ) + (E : ℤ) * ((p - 1 : ℕ) : ℤ) by
    push_cast [Nat.cast_sub hmul, Nat.cast_sub hpre]
    exact iden)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset
open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

theorem lastPrime_not_weird_of_small_excess_check {B u p a C G : ℕ}
    (hu : 1 < u) (hp : p.Prime) (hp3 : 3 ≤ p) (hc : u.Coprime p) (ha : 0 < a)
    (hbound : u * p ^ a < B)
    (hprim : ∀ d ∈ (u * p ^ a).properDivisors, d.Deficient)
    (hC : 0 < C) (hG : 0 < G)
    (hwidth : (2 * G + 1) * (2 * C + 8 * G + 8) ≤ ∑ d ∈ u.properDivisors, d)
    (hdef : 2 ≤ u - ∑ d ∈ u.properDivisors, d)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hdense : DenseLowSums u.properDivisors C G)
    (hsmall : let s := ∑ d ∈ u.divisors, d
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
    have h := (Nat.le_mul_of_pos_left (2 * C + 8 * G + 8) (by omega : 0 < 2 * G + 1)).trans hwidth
    omega
  have hdefT : 2 ≤ u - T := hdef
  have hsC : C ≤ s := by omega
  have he0 : 0 < E := Nat.sub_pos_of_lt hw.1
  have he : (∑ d ∈ n.divisors, d) = 2 * n + E := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hab : n < ∑ d ∈ n.properDivisors, d := hw.1
    dsimp [E]
    omega
  have hcastE : ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) - 2 * (n : ℤ) = E := by
    rw [ArithmeticFunction.sigma_one_apply, he]
    push_cast
    ring
  by_cases hlow : E < C
  · rcases hsmall E he0 hlow with ⟨t, ht, hsum⟩ | ⟨hrem, hpower⟩
    · have hsub := properDivisors_subset_of_dvd hw.1.pos (dvd_mul_right u (p ^ a))
      have hcast : (∑ d ∈ t, (d : ℤ)) = (E : ℤ) := by rw [← Nat.cast_sum, hsum]
      exact hw.2 (pseudoperfect_of_excess hw.1.pos (ht.trans hsub) (hcast.trans hcastE.symm))
    by_cases hfirst : a = 1
    · have hfirstE : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E := by
        simpa [n, hfirst] using he
      have hmul : D * p = s - E := lastPrime_dvd_of_excess hp hc hfirstE
      exact hrem (Nat.mod_eq_zero_of_dvd ⟨p, hmul.symm⟩)
    · have ha2 : 2 ≤ a := by omega
      have hdefu : u.Deficient := by change T < u; omega
      obtain ⟨hforced, hid⟩ :=
        lastPrime_forced_of_small_excess hp hc ha2 hdefu (hlow.trans_le hsC) he
      have hpow : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
      rcases hpower with h | h | h
      · exact h hforced
      · rw [← hforced] at h
        exact hbound.not_ge (h.trans (Nat.mul_le_mul_left u hpow))
      · rw [← hforced] at h
        exact (h.not_ge ((Nat.mul_le_mul_left (2 * u - D * p) hpow).trans_eq hid))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have high : (C : ℤ) ≤ (ArithmeticFunction.sigma 1 (u * p ^ (j + 1)) : ℤ) -
        2 * ((u * p ^ (j + 1) : ℕ) : ℤ) := by
      change (C : ℤ) ≤ _ - 2 * (n : ℤ)
      rw [hcastE]
      exact_mod_cast Nat.le_of_not_lt hlow
    have hTZ : (∑ d ∈ u.properDivisors, (d : ℤ)) = (T : ℤ) := by simp [T]
    have hbig : (2 * (G : ℤ) + 1) * (2 * (C : ℤ) + 8 * (G : ℤ) + 8) ≤
        ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      exact_mod_cast hwidth
    have hdefZ : (2 : ℤ) ≤ (u : ℤ) - ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      omega
    refine certified_prime_power hu hp hc hp3 hprim (C : ℤ) (G : ℤ)
      (by omega) (by omega) high hbig (fun _ => hdefZ) ?_ ?_ hw
    · intro y hy hy'
      rw [hTZ] at hy'
      have hyn : y = (y.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      obtain ⟨t, ht, hs'⟩ := hcover y.toNat (by omega) (by omega)
      refine ⟨t, ht, ?_⟩
      rw [hyn, ← Nat.cast_sum, hs']
    · intro k hk hk'
      rw [hTZ] at hk'
      have hkn : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      obtain ⟨i, hi, hik, t, ht, hs'⟩ := attained_below_of_gapUpTo
        (gapUpTo_of_central_and_low hG hT hcover hdense) hG (k := k.toNat) (by omega)
      refine ⟨(i : ℤ), ⟨t, ht, ?_⟩, by omega, by omega⟩
      rw [← Nat.cast_sum, hs']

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
  (List.range C).all (fun E => decide (E = 0) || bits.testBit E ||
    decide ((s - E) % D ≠ 0 ∧ (q < b.next ∨ q % 2 = 0 ∨ B ≤ u * q ^ 2 ∨
      s + E * (q - 1) < (2 * u - D * q) * q ^ 2)))

private theorem coordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

theorem lastPrimeBoxOk_closes {B G k : ℕ} {b : Box}
    (hok : lastPrimeBoxOk B b G k = true) : b.ClosedBelow B := by
  dsimp only [lastPrimeBoxOk] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hu, hG, hC, hD, hr, hwidth, hpre⟩, hfixed⟩, hdata⟩, hden⟩, htail⟩, hlow⟩ := hok
  intro xs ys ⟨hfit, htailFit, hlen⟩ hv hB hw hprim
  have hxs : xs = b.minimum := coordinates_eq_of_fixed hfit hfixed
  subst xs
  have hyLen : ys.length = 1 := hlen.trans hr
  obtain ⟨⟨p, a⟩, rfl⟩ : ∃ y : ℕ × ℕ, ys = [y] := by
    cases ys with
    | nil => simp at hyLen
    | cons y rest =>
      have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
      exact ⟨y, by rw [he]⟩
  obtain ⟨hpNext, hp3, hp, hodd, ha, _⟩ := htailFit
  have hnum : number (b.minimum ++ [(p, a)]) = number b.minimum * p ^ a := by
    rw [number_append, number_cons]
    simp only [show number [] = 1 from rfl, mul_one]
  rw [hnum] at hB hw hprim
  have hvm := primeCoordinates_left hv
  have hsum := divisorSum_eq hvm
  have hproperSum := properSum_of_validCoordinates hvm
  have hsub := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number b.minimum)
  have hc : (number b.minimum).Coprime p := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hp hvm.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (p, a) (by simp)).ne.symm
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hvm hdata hpre hC hG hden htail
  rw [← hproperSum] at hcover hwidth
  have hdef : 2 ≤ number b.minimum - ∑ d ∈ (number b.minimum).properDivisors, d := by
    rw [hsum, hsub] at hD
    omega
  refine lastPrime_not_weird_of_small_excess_check hu hp hp3 hc ha hB hprim hC hG
    hwidth hdef hcover ((lowDensityOk_sound hnd hden).mono hseed) ?_ hw
  dsimp only
  intro E hE0 hEC
  obtain h0 | hbit | ⟨hrem, hprime⟩ :=
    (by
      have h := hlow E (List.mem_range.mpr hEC)
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h :
        E = 0 ∨ (subsetBits (buildCentralCover (b.minimum.take k)).seed).testBit E = true ∨
          ((divisorSum b.minimum - E) % (2 * number b.minimum - divisorSum b.minimum) ≠ 0 ∧ _))
  · omega
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · rw [← hsum]
    refine Or.inr ⟨hrem, ?_⟩
    rcases hprime with h | h | h | h
    · exact Or.inl (fun he => (h.not_ge (he ▸ hpNext)).elim)
    · refine Or.inl fun he => ?_
      obtain ⟨i, hi⟩ := hodd
      rw [← he] at h
      omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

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
    · obtain ⟨⟨G, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · exact lastPrimeBoxOk_closes ‹_›
      · contradiction
    · exact closedBelow_of_closed ((boundedPalettePruningWith true).sound h) B

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def splitPivot {α : Type} : List α → ℕ → Option (List α × α × List α)
  | [], _ => none
  | a :: as, 0 => some ([], a, as)
  | a :: as, i + 1 =>
    (splitPivot as i).map fun (left, pivot, right) => (a :: left, pivot, right)

private theorem splitPivot_rel {α β : Type} {rel : α → β → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ rel as bs) (i : ℕ)
    {left : List α} {s : α} {right : List α}
    (hs : splitPivot as i = some (left, s, right)) :
    as = left ++ s :: right ∧
      ∃ ys x zs, bs = ys ++ x :: zs ∧ List.Forall₂ rel left ys ∧
        rel s x ∧ List.Forall₂ rel right zs := by
  induction h generalizing i left s right with
  | nil => simp [splitPivot] at hs
  | @cons a b as bs hab habs ih =>
    cases i with
    | zero =>
      simp only [splitPivot, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, [], b, bs, rfl, .nil, hab, habs⟩
    | succ i =>
      cases hp : splitPivot as i with
      | none => simp [splitPivot, hp] at hs
      | some triple =>
        obtain ⟨ls, p, rs⟩ := triple
        simp only [splitPivot, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        obtain ⟨has, ys, x, zs, hbs, hy, hx, hz⟩ := ih i hp
        exact ⟨congrArg (List.cons a) has, b :: ys, x, zs,
          congrArg (List.cons b) hbs, .cons hab hy, hx, hz⟩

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
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have he := hx.2.2.1
    obtain ⟨hm, hc, hbound⟩ := ih
    simp only [List.map_cons, number_cons, Slot.minimum, exponentCost]
    refine ⟨Nat.mul_pos (pow_pos hp _) hm, Nat.mul_pos (pow_pos hp _) hc, ?_⟩
    calc
      s.prime ^ s.exponent * number (ss.map Slot.minimum) *
          (s.prime ^ (x.2 - s.exponent) * exponentCost ss xs) =
        (s.prime ^ s.exponent * s.prime ^ (x.2 - s.exponent)) *
          (number (ss.map Slot.minimum) * exponentCost ss xs) := by ac_rfl
      _ = s.prime ^ x.2 * (number (ss.map Slot.minimum) * exponentCost ss xs) := by
        rw [← pow_add, Nat.add_sub_of_le he]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) hbound

def indexProduct (cs : Coordinates) : ℚ :=
  (cs.map fun x => index x.1 x.2).prod

theorem indexProduct_cap {ss : List Slot} {xs : Coordinates} {room : ℕ}
    (hf : List.Forall₂ NumericalFit ss xs) (hc : exponentCost ss xs ≤ room) :
    indexProduct xs ≤ indexProduct (ss.map (exponentCapSlot room)) := by
  induction hf with
  | nil => exact le_rfl
  | @cons s x ss xs hx hf ih =>
    obtain ⟨_, ht, _⟩ := cost_pos_and_bound hf
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hd : 0 < s.prime ^ (x.2 - s.exponent) := pow_pos hp _
    change s.prime ^ (x.2 - s.exponent) * exponentCost ss xs ≤ room at hc
    have hhead := (Nat.le_mul_of_pos_right _ ht).trans hc
    have htail := (Nat.le_mul_of_pos_left _ hd).trans hc
    have he : x.2 ≤ (exponentCapSlot room s).2 := by
      cases hs : s.fixed
      · have hl := Nat.le_log_of_pow_le hx.1 hhead
        have he := hx.2.2.1
        simp only [exponentCapSlot, hs, Bool.false_eq_true, if_false]
        omega
      · simpa [exponentCapSlot, hs] using (hx.2.2.2 hs).ge
    simp only [indexProduct, List.map_cons, List.prod_cons]
    exact mul_le_mul (index_le_of_numericalFit hx he) (ih htail)
      (coordinate_prod_nonneg xs) (index_nonneg _ _)

private theorem cost_append {ls rs : List Slot} {ys zs : Coordinates}
    (h : List.Forall₂ NumericalFit ls ys) :
    exponentCost (ls ++ rs) (ys ++ zs) = exponentCost ls ys * exponentCost rs zs := by
  induction h with
  | nil => simp [exponentCost]
  | cons hx _ ih => simp only [List.cons_append, exponentCost, ih, Nat.mul_assoc]

private theorem jointCaps_sound {B : ℕ} {b : Box} {xs ys : Coordinates} {i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hfit : b.Matches xs ys) (hsize : number (xs ++ ys) < B)
    (hcheck : jointExponentCapOk B b i threshold = true) :
    ∃ cs, indexProduct (xs ++ ys) ≤ indexProduct cs ∧ capNonabundant cs = true := by
  cases hp : splitPivot (exponentCapSlots b) i with
  | none => simp [jointExponentCapOk, hp] at hcheck
  | some triple =>
    obtain ⟨left, pivot, right⟩ := triple
    simp only [jointExponentCapOk, hp, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨ht, _⟩, _⟩, hlo⟩, hhi⟩ := hcheck
    have hf := numericalFit_of_matches hnext hodd hfit
    obtain ⟨hslots, before, actual, after, hactual, hb, hx, ha⟩ := splitPivot_rel hf i hp
    let room := exponentBudget B b
    have hcost : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ room := by
      obtain ⟨hpos, _, hbound⟩ := cost_pos_and_bound hf
      apply (Nat.le_div_iff_mul_le (exponentCapSlots_minimum_eq b ▸ hpos)).2
      rw [← exponentCapSlots_minimum_eq, Nat.mul_comm]
      exact hbound.trans (by omega)
    let w := pivot.prime ^ (actual.2 - pivot.exponent)
    let l := exponentCost left before
    let r := exponentCost right after
    have hjoint : l * w * r ≤ room := by
      simpa only [hslots, hactual, cost_append hb, exponentCost, Nat.mul_assoc, w, l, r] using hcost
    have hlpos : 0 < l := (cost_pos_and_bound hb).2.1
    have hrpos : 0 < r := (cost_pos_and_bound ha).2.1
    have hp0 : 0 < pivot.prime := Nat.zero_lt_one.trans hx.1
    have hwpos : 0 < w := pow_pos hp0 _
    have hlo_cap : l ≤ room := (Nat.le_mul_of_pos_right _ hwpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hro_cap : r ≤ room := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hlpos hwpos)).trans hjoint
    have hw_cap : w ≤ room := (Nat.le_mul_of_pos_left _ hlpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hcombine (R e : ℕ) (hl : l ≤ R) (hr : r ≤ R)
        (he : actual.2 ≤ pivot.exponent + e) :
        indexProduct (xs ++ ys) ≤ indexProduct (capCoordinates R left pivot right e) := by
      have hleft := indexProduct_cap hb hl
      have hright := indexProduct_cap ha hr
      have hpivot := index_le_of_numericalFit hx he
      rw [hactual]
      simp only [capCoordinates, indexProduct, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons] at hleft hright ⊢
      exact mul_le_mul hleft
        (mul_le_mul hpivot hright (coordinate_prod_nonneg after) (index_nonneg _ _))
        (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg after))
        (coordinate_prod_nonneg (left.map (exponentCapSlot R)))
    by_cases hbelow : actual.2 < pivot.exponent + threshold
    · exact ⟨_, hcombine room (threshold - 1) hlo_cap hro_cap (by omega), hlo⟩
    · have hpower : pivot.prime ^ threshold ≤ w := Nat.pow_le_pow_right hp0 (by omega)
      have hcharge : pivot.prime ^ threshold * (l * r) ≤ room := by
        calc
          pivot.prime ^ threshold * (l * r) ≤ w * (l * r) :=
            Nat.mul_le_mul_right _ hpower
          _ = l * w * r := by ac_rfl
          _ ≤ room := hjoint
      have hroom : l * r ≤ room / pivot.prime ^ threshold :=
        (Nat.le_div_iff_mul_le (pow_pos hp0 _)).2 (by rw [Nat.mul_comm]; exact hcharge)
      have hlog : actual.2 - pivot.exponent ≤ Nat.log pivot.prime room :=
        Nat.le_log_of_pow_le hx.1 hw_cap
      have hbase := hx.2.2.1
      exact ⟨_, hcombine _ (Nat.log pivot.prime room)
        ((Nat.le_mul_of_pos_right _ hrpos).trans hroom)
        ((Nat.le_mul_of_pos_left _ hlpos).trans hroom) (by omega), hhi⟩

theorem jointExponentCapOk_closes {b : Box} {B i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcheck : jointExponentCapOk B b i threshold = true) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  obtain ⟨cs, hle, hcap⟩ := jointCaps_sound hnext hodd hmatch hsize hcheck
  unfold indexProduct at hle
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at hle
  have hc : (divisorSum cs : ℚ) ≤ 2 * number cs := by
    exact_mod_cast (of_decide_eq_true hcap : divisorSum cs ≤ 2 * number cs)
  have hz : (0 : ℚ) ≤ number cs := by positivity
  have hupper : (divisorSum cs : ℚ) / number cs ≤ 2 := by
    refine (div_le_div_of_nonneg_right hc hz).trans ?_
    by_cases h0 : (number cs : ℚ) = 0 <;> simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hle.trans hupper)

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
    · obtain ⟨⟨i, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨threshold, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · rename_i hcheck
        exact jointExponentCapOk_closes hcheck.1 hcheck.2.1 hcheck.2.2
      · contradiction
    · exact (lastPrimePruning B).sound h

def checkJointExponentBlock (B : ℕ) : ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockWithPruning fangOddSplit true B (jointExponentPruning B)

theorem checkJointExponentBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkJointExponentBlock B fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def rawFangClosedBelow (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private theorem rawTail_eq (ys : Coordinates) (next : ℕ) :
    ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next = TailFits next ys := by
  induction ys generalizing next with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    simp only [List.foldr_cons, TailFits, ih]

theorem box_closedBelow_iff_raw {slots : List (ℕ × ℕ × Bool)} {next remaining bound : ℕ} :
    (⟨slots.map (fun s => ⟨s.1, s.2.1, s.2.2⟩), next, remaining⟩ : Box).ClosedBelow bound ↔
      rawFangClosedBelow slots next remaining bound := by
  simp only [Box.ClosedBelow, Box.Matches, Slot.Fits, PrimeCoordinates, number,
    rawFangClosedBelow, List.forall₂_map_left_iff, rawTail_eq] <;> rfl

end OddWeirdSubproblems

end FangRankSevenSharedAF064F3CEFE1B891

namespace FangRankSevenLeafE4CF29F5284125E8

open FangRankSevenSharedAF064F3CEFE1B891.OddWeirdSubproblems

namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block0 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨337,1,true⟩],489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      27 1385 0x3eb07c302bb14c29babc70ca7dd9a9106ebb3e3ed02f79698c101e18da8a77d87b2eb4b84b88d1981bdaf18eda3f9300005038c01a4b6d305acd19503c6bbff01e49b87018ebff146d8fd1600070181018cdb06c2cd0392e30294b901accf6fb937a51aed0d9507f303eb1d1b00110181010e05bf03000505b90103f31ae002bb14ed80b4ef0cc1b3b9a906f9d5bca502fda4d0d901e4e2e3cf7f8c9af34ca0f6c519b5d29719a18ed12f0005018501f5dfbf03cdefe707000501850190e98947ecb5060007018501a1e306c2cd0399ab080012018501f3010013018501af010005028701a9020003f71ae402bb1582b2f9c30cce9ec8f50780e6a8c10380abece501e6cdc1a301808ecef74cef95e119cfdccb19bb83fd1085f3bf07fdefd303d1c9db3f000501820191fdd548b691060007018201aca706c2cd039ccf080012018201f7010013018201a8010200000003fd1aea02bb15a2bee0c10ce1bfa0a7078bbfcaeb0384f6d6f701e9adcde10181d29cfd4de4c4cb19f6ec9919e1f3ff3600050180018a87f103d790c907000501800193dcc749a4db060007018001bc8d06c2cd03a1c508001103b20103fd0200130180019d01010000058b020004891af602bb0d8880cf8b07a0f28fbf038e8cab9b01eeede6dd0184d9b9894fcfa29f1ac58bb51aafd48334000501b101a2b8ad03e29ea507000601b1019aab4b81ef05000701b101dbd906c2cd03abb108001201b1018901001301b1018a010200001104030309000605c7011e11050f03010101120000003b01050f000505b30101050d051402020112040201140d000b02a6018b1af802bb0d8eb696f107a4bac5cd038fcff9a101efe395c701859ad38b4ff6b1ed1ad290cf1abcced92a000502a101a6c0b703e48b9f07000501810197e4d14ba6dd20cd8113c7e70ae0fb06c2cd03ad8315000c018101180100050181018b01001201810105870101000000049d1b8a02bb0dc8989d8707c4c6accb039db0b7d701f883bb810189e5bd9d52d6beab1bc7bfb91bb19edf1085f3bf0990b4f505bd869303f4dfe942000501a00188f6d14df2bb21b18713c7e70b90ad06c2cd03bbe515000c01a0011901000501a0019d01001301a001ed0101000003450318341202030e0106010c00000006030558041c24240a02050601010e0025000a01ad01a31b9002bb07cf9fcef503a1fba1e901fae3c7bf018ba98ba353cbed951beecf871bd88ee11085f3bf08d7a1af03faa6d702a5b58901a8e29d4ee1852dd29b13c7e70ba09306c2cd03c0db0294b901a5ef56d727bf17d91707f307b704a302d102bd02bb693f2d23150f09070503011104e501010000010301050102020505040603010d010501040a06010d160000000902030204020303070e1b010105010606071201a3000a02d001d9020a0101040c0e0101050a01010c0504d7020201010f02200d03330d10010c0504d10204070202110902030104010406013200056501cb02011202050404020c05010c00050299010b0302000501d101030d050402080801030101120504bb020c0102080a0105040106081b00064e01b9020801030c2d072017090907010c0504b3020f000004d318000501ab01010f012f012c1103040b0101100504d1021c0311030109030c04010a0504cb02060201090304401c14030504042d00065a0102010301020101010801010102030402010201010201010a07011a0504bb0228040101011603010402010405040301100504b9020b000004cd02033b042d0a060c09080504cb020e01030904030f010405020401010e0504c1020e01010102010f010405040602030108100506000027120101020301020202012409160401060c0904050116018600091c0104cb020d042f340110050303020a0504c1020313002d0101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block1 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨337,1,true⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block0 (.nil))
      23 1790 0x79b020004000601c90111cbe6fa890ac78ac99f07c587c6cd05eeccfe8303c2ae98b519000a01b00101968fb2e705001001ab011485edab1085f3bf08000801a3010502d201a1c68b048195ef07000502d20185d6d102eec6bd02af8a0a0005049001029d8c9301e49b8708002801830129010012018301079a0101020404020c31010309051a25040e0534e3b4ee9b03a507c302bb02c1d7ecef01c181c1a96b9da4a540ab95e315b987a115a7deb7078d9fbd06d7a4b904a1c68b44000801c7014df7dd28dd9513c7e708d4b506c2cd02d9ad12001101c701a51902001201c70103cd01040000270106010118062503030a11000906c70106ef020003af06000501de0181a5a5db0ae796b09d07dbfdd9a70680b78cc903cd87badf02c9a9f38d01c5ccabbb0199d7e8f56de3a6af41eee3e915faa1a315e8c3e514c2e6c13b000501da01a2ebf706ebcceb05acd19504aec0e1048dae8d039ae3f3038ef7b302f7a0f702b6a3fd23000801be014fe4d729d8ff13c7e708eedf06c2cd02e1c712001101be01af2702001301be01ee0101020402050405072e02093a0d010e0503b7020101010301030201011020030c0109040201300f0101160505000006e7020003b13600050196018bfec8850aedcbf88307e0c8c3b90683ffc2d703cf99a88102caedc19301c6c1daa5019ab38dab6ea4c0b14295f3b71687a6bd15f5bebb370005019101a794e904b18cbf02a5b5890188f6d150948929f1e113c7e708f48106c2cd02e39921000a01910117d9020005019101b11f020013019101e60103b70203000006cf020003b70e0005018e01ac8aaf830b80eccfb507eea981ef068ed8e58103d5ceefe702cfb8aba501c9a1e6e36fe88eb7438ba2a116aeb68b169caebd320005018e01b48fbf04b8efd902a9a4b10188f6d151a29f2abc8713c7e70983e706c2cd02e88f21000b018e0181010005018e01b7010014018e01ce010005018e01c1020003bb050005018e01c1bcf3d70b8dd7df8107f7bed6930695e9d19d03d9f2caab02d2bfc7b101cb8cc4b770eac2bb43d9c1bd16c8c0bf16b6a3e932000505fa01bce1a304be879502abff8d0188f6d15281832aedcb13c7e7098eab06c2cd02ebb3210009018d0181189d030005018d01bb010014018d01c001000504d801ad020003c107c302bb12e1c8dad50ba0f8b6b308859f94c906a0c2f3c702d78ab1c301cdecd0f572ae90c144cef0a716efd08d16dd93eb15b0c0cf07c9dbf9079095c5039fcbfd47000501b4018ac3ff40d2f706000701b4019e9106c2cd02f0a908000801b40134cf18c704000501b401c101001401b401ac010200001d010510010818030b0404030c00000002050103020106111303020409020a011026000b03bd01c9010005018a018cade3fd0bbaced5cb0897cabd9106aee4cbff02dd98e9db01d1c28c9d74b2f8c945ebaedf17a3e4f51790fec315e1a1c707daffc107a0b5ed03a6ffe53d0005018a018cfff741e6af060007018a01b39906c2cd02f6f1080008018a0135c718ff040005018a01c9010014018a019301000603bd01cd010005018d01a1e0a8d10bc7b9e59708a0e091b506b5f5b89b02e0a085e701d3ace9f175b5accd46b9cdfb17bdefa917aaf3ef15f9d28307e3d1a507a8c68103aad9d93d0006018d019df342b08b050007018d01bddd06c2cd02fa95080009018d0183199b030005018d01cd010014018d0187010100000683020003cf0b000501a601acb9cafb0bcdefacfd08a5aafbc706b9bdeea902e1e3d3ed01d4a298db75f6c6cf46e0ddc917caf4c317b7eec51685eaa107e7fa9707acce8b03acc6d33d000501a6018eecf142d4f906000701a601c2ff06c2cd02fbe708000801a60136a119a904000501a601cf01001301a601068201020000060402050324620a245c010e190309011017000c039d0103d307c302bb13c1ec8fcf0bdadabcc908aec0cfeb06c0cedac502e4eaeff901d68cf6af76f8fad347aefce517e4fef717d1e3f11085f3bf07f0cbfb3c0005018501b0a0c703000501850188f6d1439ed5060007018501cdc306c2cd02ff8b0294b901a5ef5c9337a519c5140005018501d31e020013018501f7010006018501df0100050185018283ddcb0c819bebad06d6819f9902ee80c49d01dbcd8fab7a8096df4999dab918b39e93189fc3f52800050185018ac1a7030005018501bbaea30300050185018b828d44fbe906000601850109ed8f06c2cd0388f70294b901a8b35c9337a51a99150005018501df010014018501d901000501850103e707c302bb14ace8e6f30c9af28ac506e4a2f7d102f48efcb501dfa2cad37c84fee74ab698f118e7b2fb18d3aecd1085f3bf089be4ef05acd19503c2e28b01e49b87018daba5468fa120cd8113c7e70a829706c2cd038fbf0294b901ab9b6fb937a51ad10d9507f303e71d02d102bd02bb693f2d23150f09070503010e05c701010182002b0101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block2 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨337,1,true⟩],381,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block1 (.nil))
      18 1405 0x604040517018f070f060a020801020f0006140123520d0e1f040147061d051a07010e0f00100eeb0102ff02000502b50180c6edeb04000501970106edf9e5f70500050192010399dafcaf05000a018d010188c8fee5050010018801129ea0f11085f3bf0800380180011307d70109990104d1023081d4c9c102ff0d000502d901cd90f58d05aaecf9f902a4d3a1fd01afcbc7cb61c6b5ff3ac3ed9913c1a4b313b1c3d506bb96c7068a8afb03f0a7912f000502d9019bceff46f3a727b1eb169dc907f0af07b4c302ba970294b901bcc16fb937a51af70efb07f302ff27001402d901cc01030000020302090e014602182a100e020c080315000a09fd0108e50200038506000502fe01a0d2d4e904000501bb0106fbdaa4ad05000501b60103a090c49505000a01b101018adaec8705001001ac0112c2e9cb1085f3bf08000801a40105acd19503f88aab03da958f039ae3f302e887b102d2d89d1800050a83019885df0287b6b301e49b8701a883b90f00280180012a01001302d201e40104b30230e1f7febb03850c000502d201e0b1ccbf05b5c69ca302a99e8c8f01b2abd489638a84853bb99c8313e8b48113d8b3d706c8919d0696a39903f88aab2f000501d2019e87854881bd2dd29b16ca9308809507c3b102bf8d0294b901bfbb1b000501d201ad0f9907f3038507001402d201b2010400000302020204080c17010d08040c0000000101021401010247011434210501040203011228000714011208030403120a1301060e050c0d000d04d7018d01000502a401cbb7de91040005018f01078e85ccf5050005018a0103a8d7f99d05000a018501018dc7fddf0500480180011f01001302ac01a701049d0231e2a79ab3038d07c302bb09fa87ebd705c3e7f4db02afacc4a701b6818fb1658eec8d3cd5dabb149cc8e9148c9eaf06d9b4e506a6c3c10482b9a340000501ac01a1a78d49bf852dd29b1785cb08959d07d79902c5d50294b901c3b36fb937a51bf50fc107f3038d1b28001302a70193010300000f060101090f190212050a10000a02b10106019c0110e0eaa2e50a86f2fba307979ba1990f0005018d0103acfbd3e105000a018801018efec6cb050010018301138bfaff1085f3bf0800387b01210100127b01088b0104890232a2bee8af03910d000502ab01caf8e0f702b2b3e0b301b7ebed856691a0913da3f9d714b6d39d14a693db06e286c906aed3d50487d0df2a000504f401a2f7914a9de92dd29b17a3a7089fe107e18d02c8f90294b901c5af6fb937a51c990fd507f3039127001302ab0104850103000005150101010201010201051c2001030612090601141b000c04dd01039902000502aa018bcfac8d0aa0c99abb07a9c6c9e10e000501850103b5c388e905000a0180010191ebd8a30500487b011f01001302ce01d90103f30233a2ee84a7039907c302bb05d99ab9af02b8c298cb01bbc1a8ad689688993ec0b88f14eae88514d9feb306f3aa9106bef3fd0491ffd702a6b8db01a697994bdbb12dd29b17dedf08b4e907f4f502cfc10294b901c9a76feb37a51ce10ffd07f303991a68001302c901ec0103000016100301023e090101031103040303041016000b02b60107a5020004000601b80111c18dd7df0ac0d581b907c0bcdcbb05eb84c7f503c09cab9319000a019f010195b48eb1050010019a0113f9d58d1085f3bf08000801920105acd195049efaad03fedde9039ae3f30383e9d702ece7cb02add29902a5b589029bdee5240028760128010012760107a40103d30234c3a9879d03a307c302bb02c0949ee901c08c92bf6adc8aa34084869515ac8287159ae3e10788f6cb06d39caf049efaad02a5b5890188f6d14dc8ab28c4b313c7e708cf9306c2cd02d7db0294b901a5ef5c93348117d90d9507f303a31902d102bd02bb693f2d23150f09070503010e03d201047a00190101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block3 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨337,1,true⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block2 (.nil))
      12 898 0xe0606010508043802010a0b00051601090105010404011705120202080604051011000514011507090316122312030303010c0009068c010e02fb011001a00106c9a394e7050005019b010388cc929f05000a0196010182eedbb505001001910111bcdf811085f3bf08000801890105acd1950400300185012201001303ab01cf0105ab022e80f691d102ef0c000501db01aafcdb9b0999e4b6dd058ea9c9890298b6b1cd01a8a0d0fb5dbce5ef388af0a912d8fae312c9eea50698cfb705e9caab03dbc9a134000503b501958eef43f89725df9b15a6d907c69f078cf302ad870294b901b4d164ad37a519e70eab07f302ef1c28001303b501a7010300000605010102010103150105070b011814000503b501210504030114060a0b0303160c00082c010301030213054101030201150348021101051213000512010d1e4502010c0c2e16060d0a0c00000f000d03a501f501000503a501cb88c29904000501da0106d783d39d05000501d501038f81da8505000a01d001018580c8d705001001cb0111e1a7db1085f3bf08000801c30105acd19503e3acbb03c6d4df039ae3f302d99fe102c4e18d02a5b589028cc3af01fccbc301e49b8701a18ee90197c6f50188f6d1738acb6ca0af61e7834586ad40f9e9430021018f012f010012018f010a83010102040103010101132726200814020310052ee199c6cb02f51c000502e201ad858e8f059982ebb3029d819bdf01ab80ddb95f80b3f539809f9313808ab112f0dea706a5ca8d05f5e2c903e3acbb2f000501e20197c6f54586ad26ae9915d3a307d685079be102b1fd0294b901b7cb1b000501e2019d0ec907f302f507001302e201058101030000100402020101230704040a0102070201100000000f0b06010101061312030f0a02010e2900071c01060602010301010201051412040101020a0a02011415000c02a10106019c010feb94a99705000501970106e4e491d30500050192010395b7a1eb05000a018d01018792b5f90500100188011285f0b51085f3bf0800380180012101001201800109c10104e5022fc1bcfbc502fb07c302bb09c0a5e5c105a3dc8ddd02a1cc85f101ade0e9f760c481fb39f5cdfd13a799ff1397cea906b2c4e30681fae703eb8fd502a5b5890199fefb4694c326fd9715ffed07e5eb07aacf02b6f30294b901bac56fb937a51ad30ee707f302fb1b02d102bd02bb693f2d23150f09070503010e04e001030184000d0101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block4 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨337,2,false⟩],489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      24 322 0x1a0201020101221a0f1c060101010e0f000a5f01c3010005019101b5021a01010e0402190310090a0505b30203000005ad0207011f060c040210040202010c0505ab02030000070d79081112036f0f0c04030c000000030109018a0403224708011e060e0a03020101124f000a3201a1020100000b0907040202062f11010101030f0808020112000000020c057c181f3d18180b190727000a4c01058d02010000058b020405010502050218180c010104040201101a00054201f102010000020901060302142919040e0301010e000000146808082f472a01170105020c240009600104e9022143040102163411021702010c0502000004dd020605050301010315021c0a0307020e050200000106008104d73000050601cf0201000004cd0215070102020201080d0314020101030108050701140504cb020322002d0101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block5 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨337,2,false⟩],411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block4 (.nil))
      25 349 0x60304040404020403012b1c01031e020102120008460107ad020d01060c0b110802020c08010c0507a90203000007a3020d052e02602a121c06030a0507a1020300001103030206140e026c0b19243525020a0403123f000a6f01f50215050305010110160801120501020e0506f302050f01041818030d040202010c0506f1020500000c04071a0866080190020218090c3700083001ed020100001701050209000501010105310d091b07100000005103080c04140f01301203040c00001a00081d01d5020100000902061c0a01915319020f0d0501010e1500077e0106c7020100000106008106b10c00051a019902210a0910041305020b0503040c05020000068d02010000068702031202043e0404020f53090e0c0506852c00051901fd02090e0a46024612040403010c08010e0505f91400051901df02060114361303021641090c0804010e0505dd0203000005cd02011c002f0101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block6 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨337,2,false⟩],375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block5 (.nil))
      17 358 0xe0c05050201030b19190704040d01010f031213000514010605010a20180a040202100907030e000011000a6201cf020f400409142c100c18010a0509cd021303010218070b02040315010c0509c70208071102054503090f3018020902090101011205060000050103010405020104010401030101041f1a0205020103140602020301011e58000901bf0109a7020e020602021103041604020208040601100509a3021e023b0b011a550407010a05099d0205000008ef021d011a1207010203050703070c0508e93d00055e01b10204050805000601010118140301020f0701120508ad02060201020e1f0106080901010c05040000070b010401011d060112030d01031e051030000539010106008100000000089502170339081c43060203160a05088f02030000080c0205050101020101220101150c010101021d050116340009210107e302010205150301018e130702100402010e0507df02031800190101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block7 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨337,2,false⟩],339,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block6 (.nil))
      20 974 0xdf302080c040208110801024819060401018c041a08020114050df102260601040523120103040204050202040b010b0614050ddf02032621013f0404251f0101020147012c0c05010b1405060000210302111713020102045900052501030507050402010307180a000501010501a601d90210020101040d160602020c000501bf01020f03040114050dd302040201020501020403090602070702190005018b01020100061a010104031e050dcd02240a1a02020208040302010802060202040112050dc5020700000dc1020a150601230203120c010201020216040202020314050dbb020724036207091f670502180901010e050db9020601020214106107010102242444021501060a0114050dad6900060194010da9021d050101110403160101020703060202020112050da302101b00050d010101090d02100600050101010410060116050da102223f02060102164304011115000504e7010d9d020700000ce5020a040701040304180f150501060402120804030214050cdb021f16090508160415050802030c050cd5022606080101211502050104040202070a0b0712050cd30207000000000ccf0206020212470402011601012c0a2b0e050ccd0216660005019a01020202120604020808000502e901030c0b16050cc90202051a4601010c09032c120c040c060110050cc7020410034e164901010d01040204010e050cc1020e020302010219120601020803030202020312050cbd020b000050050502010405040222021901020402010309150203166100090199010bdd020608040201011a080108010202020e09010112050bdb021f020303020301010101120d0b0402021202020114050bd5021019013a090202013c29110101010e050bd1021303020606020c1c18070a050bcf02040402061202140e0c010a050bcb02051503026032071b060204010c050c00000401030104070104020405210309040804050804080303060a011a0190000a01c801e10216064b482a0706050add020b02040d37090803030102114d16020110050ad7020c050102040416080f0314030c050ad1020700001506052a1b033d06020248271d3b1003100000001507070102010a0d0d1b0908070c060410000000080604020101010718021e020e0804020401127100094501100c040102010101111305061304091e101100051801050404010704010204021b0429020210080b12130005130111011d07018506056e060705110c0e00114b010a9102191811020627042f073012070c050a8b02011701450311331c0509030502010e050a8902081f3b0607182412140a0106030101011005063a00170101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block8 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨337,1,true⟩],463,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      31 396 0x6890202010404160401170102090903020e0506851500051901fd02040e45070630220c02090b0d000501c00105f90200055e01df0204020401010101030c05042601040405100505dd020318000602960105cd020100000f0702016d0f11042464060204140601050118000801b60105c50201000005b50214010b000501cd010112131b0402030e0505b30b00051901ad020403030102040201080b210a06090e0505ab1400051501a302080c5a163213180104010a0505a11000051b018f02080b0201020101151b040c04010102011005058d02030000058b0205110d0e160103070307010202010e2c00055601f10201000050010501040609020f070e140d0305130604020114000000050b01020604010105050c1318080301061f12300009680104e9023407020402010f0d130401030105030404030101140502000004dd02020301030201050c0402010110030102010403030d0316050200000106008104d74000050601cf0201000004cd021c0f02030c010a19050f04010c0504cb02031a003b0101000100
      (by decide) ⟨231, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block9 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨337,1,true⟩],409,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block8 (.nil))
      19 372 0xc03060404020901050c141e0501021b05031213000a3d01e302040166162a130f1402010a0507df020300000b060201012515040b030c0e062100050196010b27030c010d04011106060a0c000a01e90107ad0206030403025838024a040a090c0507a90203000007a3020a0304070e0a0d0b061101010c0507a102030000110b09060203160d051d030216020a01103f000a01a101f5020c0212063b0b1a301a020c0d00065e01f30253174c0f0f020201080506f102050000300e03020227050b14070f0805020e0000000e0908070103122a0802050b04130e3300050101060c01000006ed020100000106008106d70240030101010118100801100404010e0506d502030000050601010101012401100c0803150b0210000000020e040c180e011202041e040c46000a2301c702010000053b01850703013060121e2405010501011017000b2d0106b3020100000699020a010d07044b02112d1f0308060404011005020000068d02012200230101000100
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block10 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨337,1,true⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block9 (.nil))
      20 554 0x140606101e0e1107040d030d07010e0f000a019101e302060534090102020206010a050add020202184104021204022d2203010c010210050ad702090e4402021b2e0410060a0c02010e050ad102070000080603010601050401190b01190a010d0706060550000630010c0a06040401051d030e15081902020f000702ff010f0501010401020101220101011b08030c1204011415000f039d010a9302140a014502180152040406010c050a91020116010101a305050508070a050a8b020c01150345010211371809020506020110050a89020d060f0246021833240405020c05080000140601020101060702010f0c0a23031606020203145f00050101056b01d102302c023322071e0704080c00051101cf0206020e0218170102020e05020c0509cd0203120501340d1f183009010c01020e0509c7020406040202150302080a08060e010e05080000280a10010301251110030d07040204020401124c0005019001010600810000000009a7025d0306011135120802170a0509a3020206050315120706040c02010c05099d0205000008f102070401020b0d130e0104040204010e0508e90203000008b3020a010301020103010301021301030b0e020c03010601160508ad021a03030213020c0f040406020202020110050400004c0c0306090c04092f0101021606060110018b00051401111d08035c0b0401224a241d05030e0f000b24010897020419013d0404021204033c0b0109010f1005088f020319001f0101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block11 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨337,2,false⟩],465,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      30 428 0x683021c16106b010e1648150f0a1802010e05068115000501960182020d06020201061801021308340203270d120000001107070301c60201d004140f15070b010e27000902a10105e30200054401d10210060f05020101010f1103250102021a0403120505cf1800051701c9020e0205180c4f3b61110d11070c0505c50203000005b902011a00072501b10100052501a702110408020201060c1421021d05010201100505a516000801f201059302010000058f0208010503022004610b150f01840c010e05058d1c000501b501f50201000004ed022b02050102080e000634010817061d0402011803070201180504eb02120302060202010110121c0b020b0b090103120504000004e1020804040402010101010109162204031803050401140504df020300000c0c02020b01013c0f1803066c6302013c7d14050c0116000000150a0c060603020105010201011e06130e22010401300601187a00094d0104d9020908070104060108350803030c0904050301120504d70203000004d30208030205010101081a151f0920010e0504d102033400060a0104d102010000010600810a00370101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block12 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨337,2,false⟩],403,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block11 (.nil))
      22 483 0x15080a1422018a0205112769481c080c0402011214000a2f01ed020e03080301182e07020d030604040205100507e5020300001c0d2b180b300b2603040a25000a4701b502070220045c200e06023c37110c010e0507b302510706030502010102141022040b0211040112050400000519072a0201a802040d1901b4260e013c000a01ae0107ab0211011f0303651f064210240c14010e0507a91500051901fd020801071e040523010d0d040204010e0506f702030000060b1501080102040101240501060401071e0c0401160f0804071a33000a5801f5020c07010101091402056a0248480e1601100506f302050d08010901180704071e020e0a0506100506f1020a03060e126e0422501e1e050c05060000140a042b0a01a10205062301802a30070e000050000801a701dd021201031d04034f1d214b0b1d0a170e0506db0209090106020702022426160102030403100506d92900054401cd021a0b0703070a14190402070b11040201100502000006b9020f0701030601010211090b4402030e0506b7020d020f01030102073d03041702090e0506b502050000069f021302080104031f170c06030c0c0803021005069d020300000f0231762604070b0a1907673c020224020d127100071101069302010000068d02010a00270101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block13 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨337,2,false⟩],369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block12 (.nil))
      17 448 0x60404070104010b0102030504011507090f37042a0204051819000626010507050c010504010402053126030b020209090e020a0202051a1a000b0280010aa302163b500928226812120202010c050a9b02160210015d081d0b023d240c020b011710050a970206295904080523013e29070204070111050112050a95020700001704040804050701105c12140f05030304031256000a3c01dd021004040202040202012e010c040402020101051306020203180509d50203000023050501d10503366a1e241a0c040331000a630109b50206080208060202010a182303030214020407120509b1021402030401020103020c160e16180c01100509a9020500001a0a08060703362d0705050a0207110801024400067e011f100501c3053c045c48020c0e15060e10000c4501fd0201000071080c0c010402060101010111241522020210030d0c020202011a20000517012101020625020801980b191b6e66010303100000000016000a2201bd020100000c0a0f020106050203350108253302060203121800093701089f022b02080503050202081b25020218060301011205089b02050a140101180b09190a061403010e05089902052e00190101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block14 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨337,1,false⟩],339,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block10 (.cons fangRankSevenAnchor315component_10Block13 (.nil)))
      15 1301 0xe93021e02022d0189120c06240c782c022c060510050e8902171c03018011060a0132036b041e162401010e020114050dfd020607021601b00f26155a143301081c020f010112050dfb4a0007068301f902022411050303020302070a0204040202020512050df702030829600b0195011822000504ce01f1024c150401040223031902010d000502c7010e020804040316050ddf020700000ddf02110b0632701d0802040a012c06040180170b32040114050dd9020408040c0740080408060c07010301010104100202040c0f01011a050dd30210020604041a1a04140104010b01050601020114060d100118050dcd02081f0304060408301703090873000506a50120020a040516050808000502f201c50215060207010205010102071a020111080a0102160604020118050dbb0202110924026a020204662e1601040e050db902190104050123030c0701040101010103030210070104060118050dad4e000504bf01ff02132c01b20204041a1b01a4021b110202040110050cf902031a000504f901e90210080c020f1401080908010c0c12020310050ce5021c0f660302253c1d070c0d011304250005049e01140186010103060f134d3c02010104020110050cd5020408180006029b011b0d160102020600050291010301000503010802020202020120050cd302090000063075190f04011101932212191d010e1f00051c01040103070104040801152f022c06020410020c04120116000019000a04ec01f3020d052301651d03532011010c0a010e050be7020300002612102313040d1510070419080402020201122b000920010af30210020b021b290b0b0402060202010e050ae502031700100101053601f7021b010a121a06020405010104010303080f05040314050df1020902244c070c0b02224a0222170b020110050ddf0205310005019d01dd022b040211040104090d010a050dd9020f0402030104030c160e0204040f0e050dd3021f0122020101022b000501010107080c10050dcd020407302907280203031f250607010208020312050dc5020900000dc302062b5f06010503265705280d0c050dbb020c050122020301560b0105040102182e560e040514050db9020f04021f0563040301234c0c16110708040112050dad0207000000000dab026f00051e010116020402040701030508020204040f00051b01a30209030102040401010e0b0d030103010102021301020116050da10233062f230701062e021d11030c050d9d020700000ce7020105020101020818040e0a0b25010e050ce5020d2f560a010602051d5b2a02040b0e050cdb02520f010202020215111c0301060b09060403010114050cd5020210090326610802610e161a0c060401100508000000000cd30205020a0d013d04066b0a04010c050ccd02270929060118024401011f0d02030e050cc9021c01b200080182010e0204010303070402040502020f0601011a050cc7020b0a01010216090a010401030707020710050cc10207040204564e021217060a050cbd020b0000110301050104060105180b0613010501060402040c020204020404011c5a0009019c010bdf020b030404021012080305080509010e050bdb020817000613010103070300050a010103040205020103010204090b04081e050bd5020b040301030510060604040404020a0a020312050bd1020b0212030344010201182c1e0707080110050bcf020b020204040208090601020c040804040e0112050bcb02250403020101150101010208100404020204040314050c6e00110101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block15 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨331,1,true⟩],493,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      27 1434 0x5cb020003f307bd02bb14bdbdf7f50ca4f1fb9306e9e9fda702f6bfdaa301e0d9b6957ceac8e14af3928718fbdbad18e7c6cb330005018401f5dfbf03c5d39d07000501840190e98946c8d70600070184018ab106b3df0399ab028fc301afb75ac136a71ba50cf707e103f31c1b00110184010e05ca030005018401c3020003f71acc02bb14d2bfdbd10cb1bfea9706f0eac99b02f9bffae701e2bffcf17dead3cd4bbffefb1995aaa9198180ef0fe1aae507fdefd303c9a4d93e000501840191fdd547918b06000701840194dd06b3df039ccf08000601840152c302000a018401f7010013018401c20102000005b7020003fd1ad202bb14f282b19b0cc4b4d0dd06fbabbb8902fe80abcd01e599e6fb7faae3ef4cb3a2a919bbe0e319a798a538000501b2018a87f103cedef307000503d70193dcc747fdd906000701b601a49f06b3df03a1c508000601b60153c102000903d70103fd02001301b601b601020000080603030301010116010f080101020a020403010102161c000506ca01184102020303155d01030c000c000a06c701891ade02bb15b187dcaf0cea9e9de90790ad9ee50387818d9901eacdbb8f0182ab84b34e99e9851a88cdd719f3c7912f0005018901d197db030005018901d9d3a7030009018901d6f5020007018901c3a306b3df03abb1080007018901bd01000a01890189010013018901a101010000059f0200048b1ae002bb15bbc8ce9d0cf0c595ab0793edc4df0388c19dbb01ebc0debd0182eb89e94ec09fbf1a95b5951a80a4a3390005019801d5b6e105a0b8f703dbbc8501e092fd0186becb49fb8f2082db139b9d0ac8b906b3df03ad83028fc301a2f555e726e517a31a3200050198018b0100130198019e010200000f04010312070412010116030c12000704a30105830200049d1af202bb0da9a3c8fd07b3b09aa9039682afed01f3ce9cdb0187abbacf519a89c91b88d8c31af2eac52f0005028001fbce9705b0c8c103ebead30b00080184014cc0f920e4fd139b9d0af6ff06b3df03bbe5028fc30193f73fb31a000a0184019d010012018401058202000502fb01fb020004a31af802bb0dbc98afc307bdf18c97039ac2e0d301f6a886e50188ebcaf1528dacf71baf8efd1b9981fb2e000501f70188aba905b899ff03f1a4ed0b0005780186becb4dadc72193c3139b9d0b86c106b3df03c0db028fc30195c9408d26e517a3192200057801a30100137801fa010200000004ad1b8202bb07cfb2c9f903a283b1fd01fae8b7cb018babe5ff53cdbd991bef94b31bd8d3d50fe1aae508ebc9e103fab0c33800057f01a8e5c14ee2c90600077f01a0af06b3df03c8f50292930b00067f019517a3170400057f01ad0100137f01ed0101000004e7020004b31b8802bb07d9f3bbe703a6c3e2e301fdc2a1d5018cebf6a154c0e0c71c95caed1bfeeb8b0fe1aae509aaa3d905ccc8cf03ffeadd02a098b301a3b2c94fcf972cea99139b9d0baff106b3df03cdeb02958d01a2f556d727cb17a31807e107b704b302cb02bd02bb693f2d23150f09070503011104e601020000040518420102124e090c030201010e00000003021d4104450f0f05140a01a1000a01ea01df020d033902350408030a00052f01d9020f2f05102308050709010a0504d7020102023c02122a07040804011d000601cc0103110306021301010800067301060303010203030c06040402010408051011000575010504020101040b1104010703020e050c000004dd0204010112010d02010301040103010301100504d90208040101010408120209030301020e0504d702040601020c070c010309010749000559010b0201090609050102010a0504cb020e0103010201010d04050405010103010508120504c1020b00000203010203051c69020916010d243f240505123c00092f0104d702040801070b140101040303020c0504d102080901032c141e06140107010c0504cb020526002d0101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block16 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨331,1,true⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block15 (.nil))
      23 1316 0x3bb03000501970197a583ed0af4afe8db07e5b4b8c10687e1d6cf03d1bacdc902ccbc92eb01c7bdd88d019b93c4c36ee9b0f942bf9daf169589e5168396d3370005019201abdcf103000501920193bbe103000501920186becb3ed2ff06000601920108f9c906b3df02ebb309000901920181189d030005019201bb20020013019201e70101000006d1020003c10b000501d101b6e7d9b70b87a4cfa107f2f5caf30692a2c8bd03d7e1c58b02d0fcc3d101ca97c29770a9c19b43b2c0dd16bbc09f16a9ae8932000501cc01b8ba8303000501cc019898ef03000501cc018888a53fbfcd06000701cc01898b06b3df02f0a908000801cc0134cf18c704000501cc01c11f02001301cc01d0010200000e010103030101120614030103020b060201120000003a0603020108080a141605020c280007160107040604020702120f0609080a010e0f000b01c201c901000501c201e0eba0ef0ba0c0ada90884f78e8b06a0a3e0a502d6fd84d901cde4cfcf72a9d6f344cc9ac516eede9716dca2d12d000501c201c9b69b03000501c2019fbbe703000501c2018abecd40d0b506000701c2019de306b3df02f6f108000801c20135c718ff04000501c201c901001401c201b501010000340d04010107080a1501050d06030e000000070e030949450f0c0a0f210008120110031c0f060906010a030a0b000b03ba01cd07bd02bb12f5ed84cb0bad8e9cad088df7efd706a7a4ac9902d9fda59d01cfcb96ab73a9e1df459987b91788ad9316f5dcf5330005018a01d1f4a7030005018a01a38da303000603b501d9e14198e9050007018a01a88f06b3df02fa9508000b018a019b010005018a01cd010014018a01a9010006018a01cf010005018a0180adf6b90bb3b593ef0892b8a0bd06aae4d29302dbbdb5bf01d0beb9d973e9e79545bfbdf3179594d11782ba872d0005018a01d693ad030005018a01a4f681030005018a018ca7ab41bd83060007018a01ada506b3df02fbe7028fc301a2f55ac136a719a9140005018a01cf010014018a01a301000504d40103d302000501a60195afda950bc08382f3089bb9828906b1e59e8702debdd68301d2a580b574e9f281468caae717aee3cd179bf4ab2d000501a101ded1b903000501a101a8c7bd03000501a10187c4a94285b706000701a101b7d106b3df02ff8b028fc301a4975ac136dd19c514000501a101d31e02001201a101069701010000150305245c050b17034942030306030116000e02a901df010005018801d4b585a90be5eccfff06c6e781e302e7beb7cf01d7d8d4c977ea92c547f2f1c317fbd0c117e8a3970fe1aae507f88bdd300005018801b3bbf10300050188018b828d43ded3060007018801d6d506b3df0388f7028fc301a8b30e000501880199010005018801df010014018801f70101000005e5020003e707bd02bb13feb8cce10bff88ae8706d4e899cb02edbef8d701dba5e28179eaa89d498ccbab18aeeeb9189b97df38000501a1018987f503000501a101badee903000501a1018daba544efbb06000701a101ebad06b3df038fbf028fc301ab9b0e000501a101d101000501a101e701001401a101e40102000022010101060205120a1f1a02010507041016000c018e0103eb07bd02bb1493bab0bd0c8bd69d8b06dbe8e5bf02f0bf999b01dd8ca8dd7aeab38949d9b89f18c8bdb518b4d2830fe1aae50891c68105a0b8f703beb0a501e092fd018ebff145b7ef2082db139b9d09f5d906b3df0392e3028fc301accf5ac136a71aed0cf707e103eb1d02cb02bd02bb693f2d23150f09070503010e05db0101018200230101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block17 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨331,1,true⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block16 (.nil))
      21 2253 0xb030a1246031749020a060202030e000a0ac80109ad020004000601c7010ffbcd81d305000501c20106ebea92ff05000501bd010398dc99f705000a01b80101889eddfd05001001b30112c2e9cb0fe1aae508000801ab010502dd01ef8dc903da958f07000502dd01e1d2eb02d2d89d07000502dd019387c50287b60600060fc101a584c3019e87850186becb75f0f90e00240180012c01001201800109ac0104d7022ff2e784f903850d000502ed01ca94cde505a999d5f102a3f8dbd501af959db361a89ec73ab1df9113bb9fdb13abc3ed06b996cf0696a39903ef8dc92f000502ed019e878546ddaf2cea9916ca9307edf707c3b102bf8d028fc301bfbb1b000501e001ad0f9907e1038507001402ed01d601000507ea011401010201481402024803100102031010000b07e8018d010005038601a5d0c98b04000501d20106fdebd69705000501cd0103a1908ecf05000a01c801018b85afc505001001c30112f3cac30fe1aae508000801bb0105a0b8f703f9a4f103e3f5a70c0005059901e8f5e302d9d3e5070005059d0198dbcd028cebeb070005059901a8b6fb01a1a78d0186becb78a7a1739bf7110024018d012d01001302d001e701020406112a05010801071e11030f0e0530f0f1dba1038d19000502c301e3b0abed05b79aedd902a9f99cdd01b2e2aaeb63a8b49f3bcbb8f913eebdd313deb8b506ca92e706a6c3c103f9a4f12f000501c301a1a78d4897c72cea991785cb0882cf07d79902c5d5028fc301c3b36fb936a71bf50fc107e1038d27001402c301b301030000030f0702301305024c120a04040402011016000512010514150303170205010224010c0d000d10cb0108c902000391060005029301bad2ace7040005018f010786ecb7e3050005018a0103a5aa88fb05000a018501018cb8d8a90500480180011f01001302bf01c80104ad0231aff786b5039107bd02bb09effe9af105be9bb9cd02acf9bda101b4c8f1c764a8bf8b3c98a5ed14888ccf13f7f2d906d2d0f306aed3d503feb0c5400005059601a2f79148f4d32cea9917a3a7088cfb07e18d02c8f9028fc301c5af6fb936a71c990fd507e103911b28001302ba01a4010400000891020009000601c00110e4d5f49f0a8999f8f90798edfafb0f000501b10103adddfdd305000a01ac01018f9fa9f105001001a70113bcdbf70fe1aae5080008019f010502cf0188c7ed03f2c5cb07000502cf01f3ea9702e48d9102a199d90b000502cf0194fbff03000502cf01adc2cf0300287b012a0100127b0108900104890232ae81dcdd03990d000502dc01cc9cd1b502b2f9fea901b895feff66a8d4e33db1ffd514bbaac714aae7a106e3cd8b06bef3fd0488c7ed02a199d901a697994aaeeb2cea9917dedf08a1d307f4f502cfc1028fc301c9a76feb36a71ce10ffd07e1039956001302dc01048802000509fa0103145116022a1e020c040204010e0e000b0a8401a301000502dd01999aadc50aa8dccec307afafeef90e000501be0103b89eefc105000a01b9010192dfcfeb05001001b40113f9d58d0fe1aae508000801ac010502dd0195a4ff03fedde907000502dd01fcf5ed02ece7cb02a8a2e302a098b3029bdee513000504fc01b1e1d501aa9fa30186becb7efccf79cd996088911400247b012e01001302b801d50103eb0233cbcf88cf03a30c000502b801ddde8f9702babacfd301bcd6afe568e8eff13ef28ff714fbaffd14eab8fb06f8e8a906d39caf0495a4ff2a000901bd0197c928c4b3139b9d08bbc106b3df02d7db11001101bd01a301001402b801ea0103000010020501190610010402070a02010e14000707a80107cb020003a5060005029f01a3db9fb30aaf83c68507b3f09fdf0e000501990103baabecd705000a0194010193b9a49d050010018f011485edab0fe1aae508000801870105029f0197eae9048195ef0393bbe10b002c7b012401001302c801ca0103e70233eb91de9903a507bd02bb05e19eb59102bbfadff501bdc9d39369a8f5a73f98c6b1158897bb14f7968d06fd87af06d7a4b90497eae93b000803f5014cc68f28dd95139b9d08c0d706b3df02d9ad12000b01cd01a301000501cd01a51a02001302be01e5010400000003af08000502c101d89fd8d90acec69bcf07cab293dd05f2dff2f303c4ecdec502c3bbb19f1d000501b3010196f9ca9705001001ae0114c2e6c104000801aa0106ebcceb04000502c101a4c7fb048dae8d07000502c10187eaa102f7a0f702b0e0ef02a3eef90f0009058801b6eda901af8faf0186becb0182ce8b7d8afd6088914eaeed4b86cb1b002171012f01001302a801990103cd023588df8a8b03af0c000602a8018a83f96be990b540d8d6d315c89cf115b6e7e713000501970192a2cd04a4c7fb02a3eef90b000501b701aeed29d8ff139b9d08dac506b3df02e1c711000b01b701c901000501b701af01001402a801cc010300000791020009000601b80111e2e0cac70ad4ed939107cef2c4c305f6a098ed03c6f9dbdb02c4fbc1c11e0005019a010197d39ec905001001950114cefedf04000801910106efd4f504000502c701a78de5048fe69307000502c70189d2ff02f8ffe902b295f102a59ca702a098b3130028710128010012710107900103c90235a8a1dfd503b107bd02bb01c2fda7a76ca995eb40ff8d8d15d584af15c3c4f926000501b60196c1d304a78de502a59ca70186becb4eddb329f1e1139b9d08dfdb06b3df02e39921000a01e20117d702000501e201b11802001201e20103c801040000023b0203010e050208000000060106121001060d070202020c1f000a01de0103b707bd02bb1282a3a0910ae7e1f9d707dcb3d6f50680e18adb03cda0d39d02c9bbf2a701c5d791b10199e09bdf6de9a68d41f2b0bb15fbbae915e9dcaf14f3c7b90fe1aae507a39ee506fbed9305a0b8f704aedfa304978ea50393bbe1038f8d9902fe9cbf02b6b4f702a9a4b102a098b301e092fd01ba9fe101b2afb70186becb3e8acb2082db139b9d08ef9d06b3df02e88f028fc301a2f55ac1348118810cf707e103b72b02cb02bd02bb693f2d23150f09070503010e06f70101020405010a04022e020401241404080801120503bb020301d400210101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block18 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨331,1,true⟩],351,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block17 (.nil))
      17 1671 0xde70201050a0e483c150f0206040604030e050ddf020517000610010301060405010403020401030c0005460102010102060204020301040124050dd90205030101080c130119000503c8010c0e050dd302120102010101140402120301020a02040403120508000020030118030501050104010406020105010a2f000b0dfc0110019b01069ae3a4d3050006019601f2f2cceb04000a0191017bd0eef9040010018d0110e7b5af0fe1aae5080038018501130398010dcd0106ed022bbbb780c502e10d000501fd01bebd809708d8d7e6c104ea94aadd0288f6b6f1019efaa0f758a7bcfb34fe8afd11d4d8ff11c6b7a905ece7e305cd91e503c1a4d501f9cda10186becb4097c323d49714bed70790eb06ea9d02a1c9028fc301addf60c3348118e90de507e102e1600014039801e6010300000cdd02030718340e01041501322b070c050cdb0208011b000508ed010301062501030103080604040114050cd502110d3f040403060b055f01010c050cd30205021946020118550501020102010e050ccd020102010119020f050208060901010e050a000003081140070101481912020101030e58000a02c20110019b0106a8a4b785050006019601f999c4ad04000a0191017dddec8f040010018d01118bfe890fe1aae5080038018501210100120185010cc90106a9022c99ff81a302e707bd02bb0eddffd5e108ebcccd8704f4d59ccb028db6e7d701a1d48b8159e7cd9d35f1aeab11fb8fb911eccedf05f9c4f505d9aa8303c8f69301fdeca70186becb41a39524a1e114eba107a0ad06f98b02a6bf028fc301b0d9629536a7199f0e8307e102e772001303830106a401030000140109120e040409070901010c130006038701534f140a10040201020a0a000d0ac9010bbb020004001001d50106baa5fa9d05000501d0010381cdb98505000a01cb010180c4bdd705001001c60111bcdf810fe1aae508000801be010502ef01d38dbb03bfaccd07000502ef01cdd2e102bfc4b702a098b30b000501a601f8c3b901e092fd019bd9e901958eef0f00280196012b0100120196010bba0101020401010203020e0302040102010a090112052d9889d7cb02ef1e0005019a0188839d990984e8ab8f0582d6b4b30293b7a8df01a5a198b95be7e2f5378b889312aeadb1129fc3a7068ac18d05e9caab03d38dbb0283c0af0186becb42ddad25899915a6d907b585078cf302ad87028fc301b4d164ad36a719e70eab07e102ef60001402ca01dd01040000250545620d010102020302020c12000a02e801e3020003001001b00106c7e78ccf05000501ab010387f4b0c705000a01a6010182d1baed05001001a10111e1a7db0fe1aae50800080199010502e801dadef903c6d4df07000502e801d38cfb02c4e18d07002c0185012601001302e401e20105b3022df6d1d8a902f50c000501b801a7c5f2e30997dd91d5058d97a6a10297f7d9c501a7fb82c35da7f39737feabc112d4e3eb12c5dadd06979e9f05f5e2c903dadef90287dfb50186becb43e8ff25d6e315d3a307c4c7079be102b1fd028fc301b7cb65ff36a71a9d0ec907e102f51c61001302df01b101040000080118340d0502301e1f0b010c1200051c010501030105010301020106220203010301020a0802031617000b04f0010a97020002fb06000502c401c788c8ad04000501a70106d5a89f8105000501a201038e9ba88905000a019d010184deb8830500100198011285f0b50fe1aae50800080190010502c401e2b0b703cdfcf10393bbe102d8c7950f002c018001250100120180010a9601058d022ed599d98702fb0d000502bc01aad1f89b0597d8988f029cb88aab01aad4eccd5ee883b938f1ceef12fb9aa512ebf29306a3fbb10681fae703e2b0b7028bfebb0186becb44f4d126a4ad15ffed07d48907aacf02b6f3028fc301bac54f000501bc01d30ee707e102fb07001302bc01058b010400003c060401010f0615040204090104020202011219000a02a7010601a4010fdc8aac89050005019f0106dea980cd050005019a010392b5a2b505000a019501018691e0e7050010019001129ea0f10fe1aae508000801880105a0b8f703e7bc8b03d2ecfd0c002c0180012301001201800109e90104f7022f949f849b02ff07bd02bb09b79fe79f059ed8e483029fb8aaef01acbbb3a95fe88ea539bebbe31394e9a11385acb706acb9bd068a8afb03e7bc8b02a098b3019bceff45d1dd2cea99169dc907deb507b4c302ba97028fc301bcc16fb936a71af70efb07e102ff1b02cb02bd02bb693f2d23150f09070503010e04f40103018400190101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block19 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨331,2,false⟩],499,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      26 368 0xf04070201010d770a267e0804040201100009019701cf0201000005c7020b0712064701044430010a0505c5160005028001bb020100003301e3180a0315050202010a000000080503010303020201010125140e0212020c010201011600002d00084701a502170802020c0d110501040a0403050e0502000005a30208030205030101012f01150301010e0505a102030000110c01011e066803010d3b4812050a043e00084b01058702026304103c11100704010a0505830203000004ff1700053c01f1020100001603011c650f190949280216091200057b010903050105125a0f08077f1717010c0110110007670101060081000004e90201000004e3020117311802044d0d140301010c0502000004e10202060204010c0707150f030801010e0504df020300000513030201040101150628030101030f090306011400000003021704030766296f14070106010e6000091c0104d902010101154202740604020a0504d7020313002b0101000100
      (by decide) ⟨249, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block20 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨331,2,false⟩],435,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block19 (.nil))
      21 427 0x6ff020a0802042807040a010208020c050200001d091e1b06150705030102010c21000a028f01ef0204050110070f070304080a030c0506ed020300001f070103010902380f01040e040b01010101122900053301010600810400052d01d702020202022b0702020d0501020c0506d502030000081606670201022004244a1d05010e25000801ab01bd0218060201010101170109091806010e0506bb0202110748020f07461006010102010e0506b7020303015704010402020e064a12050e0506000006af020a0104010248161a35140a0506ab020211014c040f0748020a070302010e0504000006080507020102030101130c0401130302070401031f0301180000001905022301014b426708061806018900094a01130b0d17026a02056127031c02070e000b3401a90201000006080a010102040504150501012a0e060807120000001c04070201110e052306120c01010e2a00095201069d0201000005fd0205050701061001060217010315010e0505f91b00051501e90208040753070c02381a1b0a0505e70203000005e1020501020101161d03110103010c0505dd02032900290101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block21 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨331,2,false⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block20 (.nil))
      18 392 0x80c2c03660102030c0d0206711205050601121300051601130502050504011e06011a0a15010c031011000d02ef0109bb020625014106014824010502050c0509b10203000008f302130203430b0d0302024a080305070e0508e9020300001b0501190f2403090604080204010e00004100084001d3020a03020304010119070c071105010e0508cf0216050303052a030d07060a0508c9020500002101026304050d130442300111060403103800072f01089b020a06050302010110070112020201150510050899020300000a0117060105036c1e2a4b220c2800083201df0203010611010401014515044a0c0103020403120507d702030000071a1501890e6e040816030a28000a6001d30215050301020201140908050601120601100507d10213020302010118070d0102030a010b01100507cb020500004d1103090107031b1c02090318070e000000050d0206040302091902130c010201010719020414560009220107a102010000079902040403020d0c171003070a050797020319001d0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block22 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨331,2,false⟩],355,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block21 (.nil))
      16 554 0xcf70209040214030967040301016b2b0d010f010112050ce502031b000502e401e10203021a3b0a0101194a0c060301010e050cdb020202120301391001020c381c1002040110050cd5021202184203010101481206051101010110050cd3021c340d01034d160c070102030c050ccd020f0b3d1601014a14020216010c050a00001a0606010519070b03120402021c06017100061601080c0b07081406041005050202021114100006019d0103010403000502bb0102030101011d0313070505010102041209081a1300067d01080e012d0a02100203150b0c0c001102e4010bcf021605020105171402020c06010104020110050bcb020a04040201010402180f03020202020901020602020116050bc90204130541070610024107020b0b010e050bbf0207000002190b6a0125640804030b02030704035900063901010600810400056701f302040206020202160608080202020a090210050ae50203000014050201080c0f1d0a040a0a01010a07102b000518010c0602020202140a081902030402031110110007018001135330010c0b470147012d01100b0e0f000f0194010aa5023e030104100a0a0408020c010b010e050a9b0202071203331701110601480204070106040112050a9702050000060901060104010702012f1102040202120a04031445000518011f05060601010201150e02220103190504011213000b280109f702071106013017011701340f070803050202010101140509eb02031d00150101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block23 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨331,1,true⟩],469,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      30 425 0x5fd020c070301011403021701090c03010e0505f91500051501e9020816014e184a0f0105020a0505e70203000005e1020759113a1609030d05010a0505dd0203000029015b0c05244821050d0b06043600051201100302206d040e10422907061e010e0f000a01a301cf0100052701c7020303000701f201010a0a0103170c0b0201120505c5020310000601a50105bb0201000005a7020412250a020b020903010a0505a502060501015509045b03040c0401010102100504000005a30207050101040203020c04200414010e0505a1020300005b020402030105111319060209090f04010212000000050c070301020101010101041b0302150406030225011673000901a201058702040205590403460f030809050a010e0505831500052501ff0201000004f1020100000106008104eb020d1206361217011834150a0504e92000053301e3020d060308080b01170406010204070101100502000004e102030102040302012c34012b2d08100f12100504df0203000004db02050d0403230804010b01040403020e0504d90202050e0a3d4f1b0a020508010c0504d702055a00390101000100
      (by decide) ⟨234, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block24 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨331,1,true⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block23 (.nil))
      22 474 0x10040603030201020909220e0612080406011213000901860107d5023c011909011a0b0304050a0507d1020602030113020448480b0f0708030203100507cb0205000007a3020c0605010c081c1105030a0507a1020300000799020b06050d22030406060202050c0507970203000006ff0242040208101104010506020904010e050200005702050201040103010112070b0520257c000b029701ef0201104a0c0a0e461404030a0506ed020300001906190b481a0a2369040208041204011025000701d2010081000006d9020f0401030e220104090104090c0506d5020300001110040506170d051d04041203070201102c000801b701bd020a0114030201300b0d144c1206010e0506bb020e0102030103010101010c0b010d060e07060102140506b70218040201030e0102010201011004020101040c0202030101180506000006af020a0704071413040109010b040c0506ab020b076100050101011305160203060802030312050400000230065a132456191c060a0000000f0d0903012b1a06070902010e062c000a180101060107070c370f02020606040101011011000a2e01a902010000140b0102010401020e2e0b040e140e0000000406032903190a0f0109030a0c2400090d01069d02010400230101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block25 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨331,1,true⟩],381,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block24 (.nil))
      17 355 0x67e0e030203022002244721040d00075d01040a05060104030e36070210010b06011011000510011a0605541e021b6d22030a00000d000e4901f9020401030201030f071403030806090e0509eb020300000903512c19020136552c0e110225000714011c75191e086e03180301040101010e0f000d01fa0109bb021901020f080b0e02070b02030c0509b10203000008f30204032c31331a132d06010a0508e902030000018d021b641a190203083600085601d50204071101054d401e0a0a02010c0508cf02040614030101361218281c04020709040201120508c9020500001a0524592c0a016c0d01070708010e00000061011c0f030e030c0d0d11010c4c00094301089b020b060202030202140417110104040e05089902030000051301010303010101010f3009031a010601120000001c047119500e190e13040a3a0009200107df0213030201010b08190604030902050e0507d702031700190101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block26 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨331,1,true⟩],351,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block25 (.nil))
      17 678 0xe850206020405205a03080570260614100005029f010dfd0201031b075917021e02423c0804070e050dfb020b06031d02056304040203174d29011a060512050df7021c02040239050102350008010101020b0302020204020404011c050df10209000000000ded020c1a00050c010404030d03010b020103010201030106020402020e011c050ddf02114404040114042a290801070c050dd9020b1408133000051c0102040606030e050dd302070301020401170205020b040201180005028d010714050800000cf9020504023e0901430401241907044501280b01140314050c20000502d90100000ce30206070204040f091407020e0404010e050cdb02431b022f051d050205040a050cd502030e0c013d04061951010a0103010e050cd3021604051605090604010202080404020510050ccd020402025304050101152f0b091208060110050a00000f04030e01020c0c04240404220172000601a2010906160f1301010c0d06010403110a07101100051a01050e01010402010101013212030306060a0404051415000a01010601dd01d102010a0e5d02014810020402010c050bcf0208040b4a04070c0c1830021402010e050bcb0201020301030202151702010102021002020112050bc9020404020101080f070c0c021204010e050bbf020900005c0b05021f02010519060e040e050e62000518010e080303020201010243010306130203050312000f7501f50205020f08013d04040201183b0d0207010604030214050ae5020300000c01050e1657261360040a0b17010e0000001c0a01640403010b196616150c3d00072a010462060e1565130712060a0b000518010b02060101142f02020202160301040202011213000d2f010aa7023c1456030207030804010a050a9b0201041049071832020f1e0a050a9702052200150101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block27 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨331,2,false⟩],469,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      32 370 0x10600810683020c07011a0902481b04050e167c0e04031005061a000501ea01080c0c090502012d06031921121302040503121300087801ef020103000701ab01e502110c010103041b09190a01020c0a03030601120505e31800057401d302100801050301010110090b0c1801020b02100501140502000005cb1d00053501bf020c040110185304355a15040d080d0e0505bd0203000002019601080301a80e1d1d120c010c27000701c50105ab0201000005a7020b0602080202040211090423060101180a03120505a502030000058b02050a06032303513f472108090b0d0e05023700065a0105830235040402020205120e10150319070401100505811700052101f50100053f01ed020a0209205b11041607074c23010c1302100504eb0203000004e7020a04030102120c04036501971c08010e0504e5020300000106008104e53a00050601dd0201000004d3022d0101012410090301040101010301180801120504d1020320003d0101000100
      (by decide) ⟨234, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block28 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨331,2,false⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block27 (.nil))
      19 439 0x16110105072d072b0a05020203150f0508011213000a5401dd021a0502010201051d02190c0005029d010d0b050305140507d7020300007121020a02023618120b01060d050c100201122000066a01091501e40b295c261a081410040c0e0007028501082101a9020100000b0201013601840e0c38025a1b210f29040601121900072a0107a102010000078702010000010202070202013501061f0901020401010203260a021623000a01cc01f5020811010301030201091a0124021608030101120506f3021701040141010705090c09020c0506f1020500000a020c0a1c20012a0707032303030801103e0008018601df020607030203256c1a0a4c1e051f030e0506db022d07010404042b0e13100105050404010202120506d90205000006c302041402020301010101011808020107120503020101020b1501021a0506bd0203000001850c030341090e01170106032b06020165000616010c0c040705164e070206120c0703020710110009470106b50201000006af020c05031b0b019068040d0c0b010c0506ab021018040201241e0a0a0c05070c0504000006a3021a040f17191b030a0b0b01010c05023e00230101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block29 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨331,2,false⟩],375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block28 (.nil))
      17 571 0xab70214050864040301020317473e0c03070110050aaf022a080c0301020204051b02100a05030202140602060116050aa902070d266c0a1a3c0e2218010502030101100506000022019810112d060301a20a0306220157000702c6010c030c1758060d071604020604020401100006019501170a30030301930a05224a3a0206610e10000d03cd010a8902130202071e7468240617040304010e050a83021608040403010202010118071401120711080601140509ff020b1d04020169031c01064919180d06020102120509fd020700000e07050c07451116060202021c130103015a000702800126060b01910a0724125a183207012206051012000b02cd0109c90213060a6203046e260e0a010702030e0509c702011504012204140a0501030308170e0509c1021603250163050322034626020b1102010103120509bd020700007808050c09020301010132040f2614061b03550006018801160c050106070101010413130c14100808020323060b1617000a1e01ff02010000050c0f010a510802080214160a010e14000a6601df020f03080105010220060e0d030501190106030101140508dd02285814041f014f20060b0b020a010e0508d5020500000f650702610a013c305b0a370a0f0d1402420007180106131301010401020205190d320a09231001121300094c0108a5020a0b08050401031b0227020412080601100502000007e902110c03020201081d2103021603030601100507e50262050203021d1e09010118010403010410050443001d0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block30 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,2,false⟩,⟨331,2,false⟩],333,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block29 (.nil))
      20 1442 0x12f90220081c1302040401a12d0403025b1c6201100512f7021e01060b1411060a018f14100418706c07100512f10201850c020f240f030d0503040c04043e00055d01020214030106050102010301040402220512eb020c060b2c08026c250105080302280c01a23106120512df022c0d0201790f1505336f3613011708010201120512d902442916040606020405044d0005680102040b01050302010800050394011c0512d502111138121f015d0e036502044b022024360404180006018601cf0216040c3d07220402010104040e000501d40111060603030204070102021c0512cd020708040c0b040234010115040c0402020221000503aa0103060b0110010807000508cf01220512c902130000000012c702010e11020361080201040a0a010505013c30180a2100051b01c3020501010e0b04056d030c0b04432d0201020c0c080201160512b50205080406010e1303650401010102160c3c302401140512af02040102220248130a0501010e1669030317080201140512ab021d0321015f0f1e066e0a010b02060203100512a50218030201020202180207020a050102060205010201010302020701010205030301010304240512a3020808081d0a1a08040b0e0101010402011005129d020f00000fd7021d0d01280f7f0f151418753736010e050fd3021c060803360187160217206833092e060310050fcf020c0705052c0a018e030608032c0a6c09220b3401e400051b01cd020d0b02010226060801a20101020301d30e16040c020114050fc9021d00056c010b2704019c0102020132701104282f0114050fc302060c010202260e0201851008052311026e3424100314050fbb020d000000000fb7022405030202091a1a04061b0405020e050fb5020c040f02052616010702021608070e050f9f0219042b020202080b0103010201010101060503080804020118050f9d020700000f97020b100c0b064022010404010206082002040112050f8d020e02060403091124340c020201010402040606060903060b18050f8b02190c110d2801021f080301020204031f03020c0202011601cb000701c001f9023020020804040409060608060202040110050ef30215080503082b020305010204040101020428000501cb01020a020300050185010eed025833050204030503080701070206021710050ee10214010602082f02050e040401030101030c120101020116050800000ea302150c0201012f070a0c110c01010203060c0b170114050e9f0227060302340201a226060a6c3603011c0f050312050e930227070801391d02040105020401010101010202040c0c0602040602031c0506000000000e89020906020807021013090301970005170101060201031605010204011a050dfd02130205010207010901012b0206020801040503020202060a020b1a050dfb020b061a0a511503030e5e310f0202020310050df70211187305020e0d53222002030c050df1020900000d91020901050b3675220d10246a08580d010110050d85020e022610700e2a2e02019d0c2906010e050d8302030c0201ab160c080102142001a10313190b10050cff0207019c00054c01fd021904030202070e0f19040601140204020202020314050cf9022c5c04334a22200103010a050ce5020500003205070505023202080c0c0c04020206040408060a020c0545000601a2010c01af180602040536771d0e051f0c020202011214000e018901e502080a02020e0d6a04030303224743040310050bdb020406180861040724481b0504020b170110050bd50256080201070202240205130a0e050d02020112050bd102070000130c0c010d02012d170b1702020202200a0204020201165d00051e013e0701041107040101020236080c1c0202022402060404031819000d3f010b8702120803080401061311060808030a03040812020314050b810212080a010403020410072e030c0a0c0110050af7020532001b0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block31 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,true⟩,⟨331,1,false⟩],333,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block18 (.cons fangRankSevenAnchor315component_10Block22 (.nil)))
      12 1888 0x12bf020b06030101190604015a0d010301140c04244802180b160512b502050202023d0703440202270d143922261001120512af0205061e6c060102040f030b5f36010e0512ab02040801011506060201660405060a07010a4727100e020201180512a502010101160605020102670413020c047f1101120512a3026a250a0402050102020185000506b0010504e901020604010102030700050186010201022205129d020d09000505e6018f02030105010e044705010f0a2c101a0a011005128702031504480309060252020e0602010e05128502230b020501014a1103161c35000605ee010d030401020801080800053f01040e02000705f20115020705030106000502b10101020b0300054b010601180511ef021b02052003050d00050bd001010101020602060005058601060582011c0511e902120301041c080301050d0102020302031016000705dc010fb10214010406000501a70115060a48230102120c5e122514050f9f022102330408040118000502a3011106040710050f9d02050a000507d601910211020201140f0106010102010e0005028201060206020316050f8d02140102190402010205010206010218000669011401000507b50101010e08023011040101011206321317021100056c01f902021a13022a04010131291f0a0404060110050ef3020900000ef3020c0103260d01040201040128000909ec0102020408040402020403010120050eed020c0f0b220d0804040402011211020e050ee1023d0a010620060a0206040202010102021a04020114050ed702050705020223020102030c0a0201030101031e02020116050800000106008100000ed50201190509020402020201020602060a0110050ed10205011201470b0e05252416030182000509870101060204031c0206020302010101040202060209010116050ecb021e0402020a0c0b0102050101010109020602060114050ec5020102163f38000534010115332e030e050eb7020b00000e8302240705043f0a03020a08040402050e050dfd02010c050202141204090c0101020202010103180b14050dfb0202010220020255020a090101021e4c191f060a0114050df702190512125112040201011b0a6817110110050df169000608a5010de902020602050107120e0301030104080804020112050ddf0208020c5313360e0906140a050dd9020a12064103341a0511190a050dd3020d02153a08071837110b090202010e050800004b000e09f401128d020513044c0204383507010a051287020c06010102020c0b09030102011f000603df01030c010103010301011c05128502130a46040a44120a080202010c0511f902010401020119340a05070a08020247011801120511f50202020209060c3e16010504030c0511ef0209010206064805011802263408010e0511e902050405010413050307040501040401020b010506140511e1020f74000502ab011001930105f6e09ea3050005018e0102e28ae3bb05000a0189017683cbe90400480185011f01001201850111df0108ff0229bfa1d3f502d107bd02bb0deab5f1a708a6a0aab104ce91fb8d01fcf5b4e10197e0868754a791cb32cad7ad10ee9d8f10e0ce9905caefb305acd19503acf68501eea5910186becb3da3932285a713c7e706e7bb06c2cd0294b9028fc301a5ef5ac127bf17d90d9507b702d172001303a10108ef0103000014070601260f0602010401010501120903071219000703a3010f8d0213100602100800062c010f0a010e050f8b0201120601410202030e39260902010e050ef9020c060202021a07020103020101020101010210010202010118050ef3020739000502d5011001bb01068da292a105000601b601eccbd5a904000a01b10179c3f1e304001001ad0110c2ecd50fe1aae508000801a50105a0b8f703b9d39703a6fc910393bbe102bbbbb502ae8fc302a098b31c0005018d01eafded01e092fd07002801850129010013039601ef0107b9022adceeffe702db0c000501fb019efaaacd08c5e2fffb04dfd3b8ef0284b6868b019ca0b6ed56e7acd9348ae7cf11aea2c511a09ff305e08ad105c0f9c703b9d39701f5ae9b3800050291018bf12386cd14928d0781a906dbaf029cd3028fc301aae55ef1348118b30dc707b702db230014039601b7010300004b030f0404020b00070101010308090a01061408000702ff010ed102080a18430506124601010f0a0c050ecf02030216023e010401030118181c28040110050ecb020604050104050c0b0501030105010402020302020202040204051a050ec5020f0102025b011b33042406010c050eb702095a0005029e0110019b010691e2c387050006019601eed8d2bf04000a0191017a9dc695040010018d0110cf84f30fe1aae5080038018501210100120185010eb50107a1022afcb1d5b102dd07bd02bb0ea9bb9cbb08cc89f7bd04e393dee90285f696ad019d93da9b57a7b28f34b19e8911bb8a8311acfd8505e4a9d705c581d103bc998101f6e39d0186becb3fbab723a0bb14a0fb0786bf06e0a9029ea5028fc301abe35fb7348118c50dd107b702dd1c02cb02bd02bb693f2d23150f09070503010e079a01030189000d0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block32 (hcut03 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons hcut03 (.cons fangRankSevenAnchor315component_10Block14 (.cons fangRankSevenAnchor315component_10Block7 (.cons fangRankSevenAnchor315component_10Block3 (.nil)))))
      21 1413 0xdd902060101012101030201030101010101030a040202040116050dd30208020a0e4302051635110e0d0c050dcd02022c03012d02250701042d1d0a010104040312050dc545000703a4011001e401069bb6efb305000601df01f399cdcb04000a01da017bddef9904001001d60110c2ecd51085f3bf08000801ce010503a401c1d3f503a6fc9107000503a401c197af02ae8fc302a5b5890b000501b601eafded03000503a40195f1a7018cfedb07000503a40187e564dac161e783409ea33cb6a70e0021019a012f01001303a701bf010a0102020101020101010110010206040101010f010216052bc0808be502db21000501c001c08083f708d9cce8e104ead5abfd028992a591019f8afcd758b0e1db3583d49d11d6c6df11c8a3c905edb6c305c0f9c703c1d3f501f9e7c1018cfedb409ea323d7f714928d0791cb06dbaf029cd30294b901aae55ef1348118b30dc707b702db60001403a101df010300000da7021606040218021503020a07060c050da3021102030114041407020406062500051301a1020a0e060145080c0a2e1a100404010e050d9d020716000502f9011001e10106a081d9c505000601dc01f5abbaed04000a01d7017cb993cf04001001d30110cf84f31085f3bf08000801cb010503d701c49fd303a9b49707000503d701c384a902afeeb502a5b5890b000501b301ecab9b03000503d70196dff1018de6dd0188f6d16bd6e365a4e761e78340cdd53ce2f13ad7b51d0021019401300100120194010d8f010705020904020129050404040630090810052be08bf2e302dd1c000501f601cad9a6a108e082b0c704ee9de28b028ad5f39701a080abc158f1fbdd35aae3eb11e3cbf911d59e9f05f1dfb505c581d103c49fd301fb9fe7018de6dd40cdd523f2a114a0fb0796ed06e0a9029ea50294b901abe35fb7348118c50dd107b702dd60001403bf01c7010300001d03080201022403110f0a06060306030301120000001b00055801cd02094202041b241c070306060b0c050cc9021b0301010210040e0608040c0204040110050cc70204050f030143075e020c020402030e050cc1021406050102020e0207010f010301020f0b0112050cbd0209000000000cb902005b001001c90106a997ade905000601c401f9cf95b104000a01bf017defdcbb04001001bb0110e7b5af1085f3bf08000801b3010503d701c9b78f03aea4a307000503d701c6de9d02b3ac9902a5b5890b0005019b01ef85f701e49b870198bd85018fb6e10188f6d16cf4df66b9b31900240185012d0100120185010cb801069d022ca0a3c0df02e107c302bb0ee08beaf508ecedc09304f5aecea7028ddd8fa301a1eb899559f4afe135f9838711fdd6ad11ef93cb05fab19905cd91e503c9b78f01fe90b3018fb6e141acb924a6f514bed707a1b106ea9d02a1c90294b901addf60c3348118e90de507b702e172001303b901069c01040000050e050203420147100e020b010b0e0000001a0a15030a0506030501090306010e270008650104020202021a0a06060a0802030d0006140116040306131402020705060204010e0f00051e013401030105010414030105050301050101030104020c02091819000510011104040d170b020212050a0b001402be011001ac0106b6f7ec9f05000501a701038084dd9705000a01a201018081c9dd050010019d01118bfe891085f3bf08000801950105acd19503d19aa903b5ccb5039ae3f302cca58b14002c018501250100120185010bc90105e7022d80c6f5d902e707c302bb0f8097d1f309808e97c5058087f0d10292a7f9b501a4cb95d35bb7fde736eeb1f112a4e5fb129683cd0687abef05d9aa8303d19aa90282b9a50191eee742bacf24f5f314eba107b19706f98b02a6bf0294b901b0d962953481199f0e8307b702e71c02d102bd02bb693f2d23150f09070503010e05e40103018900170101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block33 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨337,1,true⟩],501,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      25 1191 0x1d73010a1c0b451710030f0f03010e0f000c0ab80103f71ad602b914e0b9c9c70cb9efac9106f5bdeded02fbbf8ac101e3d986a77ebfd8eb4bf3828d19bb83fd19a6abaf2f0005018501f0fd9703d1c9db0700050185019091f148b691060007018501aca706bdab039ccf080012018501f7010013018501bb010005028701b1020003fd1adc02b9158091c5ed0cccf0f6db078085eccf038082c0eb01e6b4da8d018080eaf94ce6f3af19e1f3ff19ccfbe50febfe9307fd81dd03d790c93f000501820191edfb49a4db060007018201bc8d06bdab03a1c508001101820103fd020013018201b0010006028201891ae802b915bfc1beb90cf2f48bef079595ea93038989adbf01ebec81d90183838f954eced5f31aafd4831a9a9cd12f0005018001958ae903e29ea5070006018001a68f4b81ef2098ad13a89b0adbd906bdab03abb114000c01fd0119010005018001890100130180019b0101000005990200048b1aea02b90cf99fa4dd0798d8bf89038acabfcd01ecdff2fb0183c3bfef4ef5a6a91abcced91aa78ce33400057d01998cab03e48b9f0700057d0195efbd4ba6dd20a2f113a89b0ae0fb06bdab03ad831500077d01e701000a7d018b0100127d0105980200060395019d1afc02b90db2a484bb07b8b0bbaf039894e2cb01f4f2eead018886f69951d0fa8f1bb19edf1b9afe852a00057d01bd99fd03f4dfe90700057d01a6f5a34df2bb0600077d0190ad06bdab03bbe50800127d019d0100137d01fd010100000004a31b8202b90dc5a5cf8507c2f8ba91039cd898f501f7cec2930189c888a752c4ebb11bd88ee11bc1cebb310005019b01c99ec303faa6d7070005019b01a8e29d4ee185060007019b01a09306bdab03c0db08000c019b0118010005019b01a3010013019b01f5010100001502020402070101060102030140010601090a080209161c000a038001e9020004ad1b8c02b907d4c5e2df03a49df3bb01fc91f8bd018c89fbe95485fdbf1c98f48f1c81ff952900057801dda68d0483c7b907000578019fcecb5099ab0600077801babd06bdab03c8f50294b90b00067801bf0100087801ad0100137801e8010200000004b31b9202b907df8de1c103a8e1a9e501feedcca3018dcb8df754f9eee11cbfe4911ca8cfcb0febfe9308e9aad304898ea702a1db9501a1aad55187f52d88bf13a89b0bcaa306bdab03cdeb02958d01a5ef55cb27cb17d91707f307ab04b302d102bb02b9693f2d23150f09070503011104e10101000004db0202033b011103181008040c010c0504d9021402010301020101010d03060202010203090701140504d70201033d013b130102080504d10208040401010105090309060109080e0504cb0201030d260907251404030505030101d80005760103030a2308152f01090304010c050c00000801040702050103030b3e010702180201011224000a7201d90212012b051020100407060a0504d7020601020303011b040306020101010e0504d102010202102c050c04180d16060c0504cb02080702020a020401090a080102030e0504c102090000010f4a190327270f06010a000000040203035b0643150404110206010e680009220104d1020c01010101030d0e0104010404020201100504cb02031900290101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block34 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨337,1,true⟩],445,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block33 (.nil))
      23 1277 0x10021944021a300a090305130c0006069001030715033a0e0350130c05020c0d000b068001c1010005018e01c3a1eaf10b8ee18cf707f8a0e4d50696b5f8fb03daa0aefd02d2e0a1c701cba0949170f5b5ed43e086db16dd93eb16cad7c932000504c901c9dbf904c5eaaf02ac9c8b018ac3ff538f992af1dd13a89b099e9106bdab02f0a9210008018d0134cf18c7040005018d01c1010014018d01c70101000006ad020003c907c102b912edc1e5f90ba88df0af088aaebdfd06a4c0ccd302d8e4e9ff01ceefd99972f6f8d544fac8b31790fec316fe989115be8efb07daffc10794daa903a6ffe54d0006079701fff741e6af050007018d01b39906bdab02f6f1080008018d0135c718ff040005018d01c9010014018d01ac0102000006a1020003cd0b000501a90182d1e3bd0bb4e4a28b0893b5aad106abc5f6bf02dbe78e9b01d0d7bbdd73f7da8945c7e99f17aaf3ef1797f8b515d6988707e3d1a5079cddad03aad9d93d000901a901b08b02000701a901bddd06bdab02fa9508000901a90183199b03000501a901cd01001401a901a00102000016030102030102260b0f09010f120314000d068a01069b020003cf060005018a018d99e29f0bbb8fbaf90897f8e0fb06af88cbb502dda8a0a901d1cbacff74b88ae345eeb9d517b7eec517a4e8c715e29ccd07e7fa9707a0deef03acc6d33d0008018a0142d4f9030007018a01c2ff06bdab02fbe7080006018a015c9336a119a9060005018a01cf010014018a019a010200000003d308000501b201a2a9dfe30bc7e5ecd508a0ffcdcf06b68df5a102e0aac4c501d3b38fc375b8ec9746bbdac117d1e3f117bec8eb2d000504f801f0cbfb03000501ad01b0a0c703000501ad018799bd439ed506000701ad01cdc306bdab02ff8b08000604f4016e8537a519c506000501ad01d31e02001201ad01068f010100002b41070410043f07051302010c0000000c020518301701104c04120402010e25000b03cb01df07c102b913e1d9d8af0bede981e906cb9df2e502e9b1b19901d8eab78f78bb90b348a3bd85189fc3f5188be9d72e000501a2018ac1a703000501a201bbaea303000501a20189a1c944fbe906000601a20109ed8f06bdab0388f70294b901a8b30f000501a2019901000501a201df01001401a201ef01010000040103010501040201020e040617010411041218000702a80105dd020003e70600050188018bf9d3b70c8795e5a106d9a8c6bd02efb5f9d101dcb9fc977abcd39b49bdfedd18d3aecd18bfaa9f2800050188019be4ef030005018801c2e28b0300050188018bc781468fa1060007018801829706bdab038fbf0294b901ab9b0e0005018801d1010005018801e7010014018801dc0102000005d5020003eb07c102b914a189d0fb0c93ec96fd06e0adf0a902f2b89ded01dea1dedb7bbdb4cf4a8b9fc918eda3f918d98ac30febfe9308a4b6d305a3ffb103c6bbff01e1aabb018cd9dd46d8fd530007019d018cdb06bdab0392e30294b901accf6e8537a51aed0d9507f303eb1d1b0011019d010e05d401020000020b10156324093f200508050d030f011018000c018a0103f31ad202b914cba9cc830cad98fab506eeb8c48102f8bce6a501e1f1a3e37dbef7b74ba5e1a119a18ed1198ccb8b0febfe9307e8fa9303cdefe702a1db95018eff9547ecb52098ad13a89b0aa1e306bdab0399ab0294b901a5ef55cb27bf17d91907f307ab03f302d102bb02b9693f2d23150f09070503011105c301017e00230101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block35 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨337,1,true⟩],391,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block34 (.nil))
      21 1815 0xe0f1003160101040a02080b000c059001d70200038d05000502bf01b0d28afd04000501a3010782c7e091050005019e0103a3aa829905000a019901018be3abb305001001940112d586c70febfe93080008018c010502bf0182b9a303dde7db0395ccb70b002c0180012401001302d301d60104ad023191f6a0f7038d0c000502d301e9fe86cb05baf0d8ff02abc2cadb01b3db939d63ebc3c93bf3dbdf148c9eaf13fbf3f506d9b4e5069caced0482b9a32f000502d3019fa2c949bf852d88bf16e0af08959d07d0ff02c5d50294b901c3b36e8537a51bf50fc107f3038d27001402d301ab01040000400104220104140f0d1203040c000014000a02d101b90200039105000502d101c5e288c104000501b701078bcecce505000501b20103a7c6e88d05000a01ad01018d97cdaf05001001a80112ed8fd30febfe9308000801a0010507870187d0df03e2cff70395ccb702f3958d02d8ddd5130005078b01a0d7c3028c8ffb01e1aabb0b00280180012901001302a901b801049d0231d1a699c3039107c102b909f6d4b8a705c1f682eb02aec4eef701b5c2f5e164eca4fd3cc0fccb14a693db1495d49906e286c906a4aff10487d0df40000503d101a0effd4a9de92d88bf16fddb089fe107daeb02c8f90294b901c5af6e8537a51c990fd507f303911b28001302a4019c010400001208051d0e08010f0202060111000a0ce2010883020004000601940110f08283c90a90819bdf079ddca68d0f000501850103b080b3f505000a01800101908091a70500487b011309a20108820104890232d0868adb03990d000502a801d080d6c302b4c9b7af01b992bae966ede7e53ddbbea314d9feb314c994e10febfe9306f3aa910491ffd702a6b8db01a48ae54bdbb12d88bf17b8b308b4e907eec302cfc10294b901c9a76feb37a51ce10ffd07f3039956001302a8010481010400000f05040f051c021708000011000804f101c9020003a3050005029601a4e9fdb30aafd9988507b4adb5df0e0005018d0103bac8b2d705000a0188010193c2e69d05001001830113d9b8c90400087f0106c8bdc30400307b012101001302b201c80103e70233eebdf89903a30c000502c501e1cdff9102bc8f91f501bdd5f19369afdba73f9cd0b1159ae3e11589c5bb1e000501970188f6cb049efaad07000902c501c8ab2882f713a89b08cf9306bdab02d7db11001101b701a301001402c501e40104000007bf020003a50b000502db01afb1fc950ab684b0f307b8f0ec890e000501bc0103bcd6e5d105000a01b70101949cf79b05001001b20113e5bd8f04000801ae0106ccbf8504000502db01a1c68b03fad9830395ccb70385d6d102e9f6b902af8a16000504cc010299bfd7040028018e012801001302c701be010204010102031023060303010b052010080402031405348e95f4bf03a507c102b905e590d48702bdd0a48301bec9e2b569f08c813fc3a0e715a7deb71596b5cd42000501ad018d9fbd04a1c68b07000801b9014df7dd289bb113a89b08d4b506bdab02d9ad12001101b901a51a02001302aa01df010400000905010402011919020a030601030e14000704a401078f020003af060005029101e499f5ff0ad5dcad9907cfc1fbdb05f6ddfcd503c79ee4b302c595fec91d00050186010197dfcc9105001001810114a1d3ed0400087d0106e0c6cf05a3ffb104aec0e10486ddc910002c7101230100130281018e010005028101accde1fd03af07c102b901c38d98df6cb1ffc34184b2f515e8c3e515d6e6a71f0005019001a2ebf704aec0e10700080190014fe4d72995d313a89b08eedf06bdab02e1c7120011019001af1802001301fc01c7010400000006000601940111eee1f4e10adc87c68707d485b28505faa0d1cb03c9ad97ad02c6d790d701c4818a810198b9dd8f2800486c011f0100126c0107850103c90235cca5dea303b107c102b96cf2b09d41ab83ab15f5bebb15e3d6b921000501ab01a794e904b18cbf02a1db95018799bd50948929ae8d13a89b08f48106bdab02e39921000901ab01ad17d903000501ab01b11702001201ab0103c2010300000d0101010d0c40204c14020112000801ab0106ed020003b706000501aa018eb9f1870aef8990d107e1cfd5830684e8d0ad03cfd8b09b02cb9ac78101c6dcdde7019ac890896eb3c2ab429ef4cd169caebd168aa6ef14d1e6853b000501a101b48fbf04b8efd902a5c49d0187b98951a29f29f7bb13a89b0983e706bdab02e88f21000901a101b9188103000501a101b72002001301a101ec01020000350a04040a071f010c0605020c12000a01920103bb07c102b912a3c9eecb0afbdfc2ad07ead6c1d7068bedfa9903d3f5968f02ce9ceb9d01c8c4c0ab6fb4a3df42ec95b916b6a3e916a487930febfe9307bce1a304be879502a89ac90188d7855281832aa8af13a89b098eab06bdab02ebb30294b901a5ef5c9333f5189d0d9507f303bb1e02d102bb02b9693f2d23150f09070503010e06dd0101018800210101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block36 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨337,1,true⟩],369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block35 (.nil))
      16 1143 0x40104012a0802020d01040202010e0f000a03b6011001cd0106cc9ed49905000501c8010389fd9ee105000a01c3010183a9dfcb05001001be0111c4cfff0febfe9308000801b6010503c001e3acbb03c0f6b307000503c001d99fe102c0d4c907000503c0018cc3af01f9b3c7070005068d01a18ee90195d291018799bd738acb6af1c360c9871400240185012e0100120185010ac90105a5022e95d6cdaf02f50d000501f301b1f299e5099df7dca30590d0ddf70299b4f1b301a8ecc4855de6fb9138a496d712f0dea712e1b29d06a5ca8d05ec9ad503e3acbb34000503a60195d2914586ad26ae9915b0a707d6850795f702b1fd0294b901b7cb1b000502a6019d0ec907f302f51c08001202a60105a4010300000d110d014305172f1c0a01010401040210000000030d0502010e07011a03060609012800080392014d07163227130201080900060384010402030101020101191202020212070f000616011c1c0204024e1b031c064a240d080f0110000013001207ec0102fb02000502cd01d1ca968b04000501b30106d9e8f79705000501ae010390a8b7cf05000a01a9010185b892c505001001a40111e8ddd10febfe93080008019c010502cd01eb8fd503c892dd07000502cd01dee6cf02c5e8e707000502cd0190eca101fdb5890700280180012801001302d501ff010581022ef4dec2a102fb0c000502d501b0f9a6ed059b98dcd9029df8a7dd01abc897eb5fa88d9f399887f91397cea9138882d306b2c4e305f89f9b03eb8fd52f000502d50198869f4694c326fd9715dca907e5eb07a4d902b6f30294b901bac51b000501d501d30ee707f302fb07001402d501ff0103000002020201010219110805070105070e14000702f30109d5020004000601c0010fe6da93cf05000501bb0106e2efe3eb05000501b6010394c59dc305000a01b1010186ecb4c105001001ac011280e6dd0febfe9308000801a40105a3ffb103f0a79103ccfaf90395ccb702e2c0c302c9a0fb02a1db950293dced02808bb501e1aabb01a5b7db2c00280180012a01001302d401d40104eb022fb48ebaed02ff0c000502d401bdcfd8c905a29e86c502a0facbf901adaffaaf60a8eed339e5a8e513b1c3d513a1e2f706bb96c70680a29f03f0a7912f000501d40199d3d346f3a727b1eb15f9d507f0af07aec502ba970294b901bcc16e8537a51af70efb07f302ff27001402d401ea01040000100103010203010405180e040103020204090307141a000518010a100205010201100b2507011401030606011213001002a50106019c011086b28ff505000501970106f0ba86e9050005019201039af0b6b105000a018d010188fae7bb05001001880112a4f4af0febfe930800380180012101001201800109990104d102309396afdf038507c102b909d0d1a39305ace685a702a5be82a301b08bce9561ea80e13ad99a8713d8b3d713c8b3ad06c8919d068ca6e503f88aab02a1db95019c87e14881bd2d88bf16a5d708809507bda702bf8d0294b901bfbb6e8537a51bad0f9907f303851b02d102bb02b9693f2d23150f09070503010e04cc0103018400110101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block37 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨337,2,false⟩],467,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      31 405 0x6950210030201020201010f090a0d0d020602020112050693020300000c042b480f060708051e01640c140c01102e000801d301f5020b080202021003040215050b02030403100502150007018101e1020b0203010207000601010118180d060501120505dd0b00051701d9020803080105140418050e06010c0505d71200051501c70208040b0204121d1202020a0505c51000051901bf021104010101121e030108050303020e0505bd0203000005b50218030202010101011611090113010302100505b30203310006018501059f02000506019d0201000005052548051802050e0f076c05200e0000001d02030301010f0a08032412040f0e26000901950105810200054f01f902100302050102020103230d050d030401100504f71600055701ed020115034501021818410205010c0504eb02100f02030a0e1601010c010208020e0504e9020500000106008104e52f00050601dd0201000004db0208030602050101140103160101030d040401120504d90203000004d502040c01040318090f0309010901020e050236003b0101000100
      (by decide) ⟨233, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block38 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨337,2,false⟩],403,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block37 (.nil))
      21 407 0x1f0105051b091111020208080e03010f000b019d01088b02110205451b242004020a020208010e050889020806120403300c0c11074305020c0803100508872a0005028901021316024e1a0422024c20031b0601101000085701d10205080701010101180d07010201010c0101060104140507cb1a000501e9011301026e2301147c0321010c0c000b01940107c7020100000706061c04571324023636021a0602011017000a310195021c050602060113050e0a0d0505020e05078f02030000180707050404011f142f0a0101010e27000901c801078d020702150136264a0412070a05078b020300000b1407010e1206012706080110030e000000080601011b0c1c050616010702020e3600050101065901000006f30212040111240a0404020101010c0506f1021603012b090b030106020a0506ed0205000006e302070102180e050104050609050c0506df0203000006cd020a050205290704020701010704010e05025300070a01b3020100000106008106a70201000006a10202150348480f0c11010101020c05069d02032400290101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block39 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨337,2,false⟩],375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block38 (.nil))
      17 453 0x150d0401031811190402070d0608020f000702f7010705060103011f0908080c020202100c040312000601a5015a0c0101022e1a020218020403020e0f000f039d010a8f020204020202070c1c03170a050a8b020502090e014102020201181832040807020212050a89020b071548016f010503030a050a83020c4701182f0313030e0b0a05080000120218620406246f1107040204540005120124560c040703193e5001030501010e000011000701ea01040804010301120e05140e02080c0f0212000013000a3501e1020e0806021401010a0404080c0a010e0509d502030000040c0802011e0302600805244c221c020401122b000901ad0109a70224020402020101140301090902020101020c0407140509a3023e0306010c0903110608060c0c05099d02050000060501020101060335030a0f0a020202024100074f01010600810400056101e1021505030102010c0f1208110401010e0508dd0203000021040202063a050215080102020301011029000518010c0b190801015810051a0604361a160822011213000512010b090901062a0d0505090c110c0d000d280108c302340a03010202021701130502050c03010101120508bf02031b00150101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block40 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨337,2,false⟩],339,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block39 (.nil))
      18 968 0xefd020201021d05025d0a000504f30101120772290112050ef90206040603020d0d6b0913113854070e050ef3021601040407010409100a1104040802020101040205100c35000601d201ed02610b101602040c0604010102020210000801d40116050ee1020906000501d401df0211060a0f07020602040102020a020202040312050ed7023903030204020115030608070510040310050ed50202010231000503cc01010120020501010101030a000502af010604011a050ed10204010117023f02094416011506010e050ecf020606020218430202010c301a1601090310050ecb0215020114060202080301040101020408040712050ec5020d00000ec1020805080402060224010d08035900051c0102030c0804040402011a050eb7022407050428060c0201170005019201030302040a020a04020118050ea70e00060595010ea5020414460204020c01022e3c010c050e9f02140d434e0f070f0902010a050e93021201020718020c0101010302020202080802020114050e89020700000dd7020a052c02015c0b04012466061c04040110050dd3021b0407010407020101230504060402050706061d14050dcd021a0501040201013f02010301030104040a01011114050dc50207000000000dbf02260402021a0c02030101020203020208070412050dbb02080302021644010201011942060c0208020112050db9020a0e0a3f020502060c063015030d0b0110050dad020700000cd102160204050102162405010203010402100d02030114050ccd02070104010203010101010a1a1703010601051808020116050cc902060402020701040629080c060c02040406020606020316050cc70238050102020202020902160319060202011201010404020202031a050cc102020219060561060a1c024b221c02020510050a00000801901b0549190d0a110901010c02eb00095f010cbd020b030801010e080206080402020f0b0110050caf02100302030118070b01080b0704010e050cab020500002b0350050c040103022239490704063d0007170103070b481b0202020301800f0111090a011012000d0194010bb1020555020a1503183204080a010c050bad020907183e05020360020a020208010e050bab020201020203010204010b0105020304070205010203020404080b1a050ba70210020402010101010e040401031005010c0d12050b9f02090000090908040401010f14210304030e0804040112730005140127055d0f0605247e0a02030102010e0f000d33010ad9020f030201020101090f160e0604030e050ad702054307021331260705010a050ad102052600170101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block41 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨337,1,true⟩],481,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      28 392 0x18010601080a13081a1d030903040e0f000701b90105e3023a050204031806110102070308010103100505dd1700051901d9020d0801020101111b0102030f02060e0505d71400051701c9020c0809030b07061d06030a010c0505c51200051701c10205140104460c3624050708010c0505bd0203000005b5020407560512010103080505b30203270006440105a102010000059d0201000029030105010402040202020202250a120303020f140216000000120a0102050105030201061117230f0902021239000501010601840100000581040005018201f902091a32130504080c480315010c0504f7120005018001ed0202011c4102010411062d280d0c0504eb020b0201021700050b0107090402011101030201010907030102031a0504e90205000013060410082c08030c1501030c0000000e2a58080c0b0185180c010a350009420104e5020100000106008104df0201000004dd0209031203045d032c25100a0504d90203000004d50204080704010c170d05040d0101010e05023900350101000100
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block42 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨337,1,true⟩],423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block41 (.nil))
      23 388 0xc0602060e12110c050104010d070b021011000831019702040801040607121802070a0102030e05078f020300002d020e03020104251e06020d10060e2700093101078d020b03184008123611091002050c05078b0203000005150803043c03040108040c020901011028000a018201f502060c190157093a0e18010a0506f3023a0303010201020101181102030101020f020501140506f1020301030d08014c0c3a1a0e0404010e0506ed0207000006e50222033602122e30080e030a0506df5100056b01cf02020611073f0b16480307060701010e0502000032050204032c041c1b030820000c1c01b30201000009070c0501011102300622030c1200096e0106a70201000006a10204080404010101010a2401060506040103011205069d020300000695023a09050c0c11040302080204040201021005069302030000040d060604010101110b2c03011404020403120000000d0d0101051e040267050e03136c1b0a10650009190105f50205144f461704070c02010a05021000250101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block43 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨337,1,true⟩],381,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block42 (.nil))
      19 470 0x7040103190c0104110f0204120d0e0f000901b40109e5021c1301130f08020d080509e1020e0402020201010119020a0605011009100509d502050000020401434206034a3212043101170e0000003a000602a501000009a9020b02030101020101010123010802010102080a020201160509a30201245f0134160707020201040c05099d020500002202020761091b4d2a0d010d0102420006029b01374d1b014b4803130c030a0b000718010e060602030501030247100b060201021011000c4101e302090b0d1803120202080508dd020300000516030203010123011c0f07100103031023000512010423015f22010379110f02010c00000f000a4201c50202183d0a0148141d080508c302040519380e182b220404060402030e0508bf0205000006040406050101021105101c07031608030212380009019401088d02130204072e010304040605040c050889020f05160101560701024d11030c050887020500000106008107d30219023b0d12063a0e100404010c0507d1020b0204010102072c0801070206010e0507cb020500000a13010401013d070201010d0b0606011000000024035804050b1b094d24160a760008140110011d076e02235e1d0b0b010c0d000b0f0107c7020104001b0101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block44 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨337,1,true⟩],349,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block43 (.nil))
      20 877 0xec7021c086c0218631b02100404050c050ec5020b0605170706560b02040203026a1f1b0e0112050eb70205000000000eab02012806010201010101010c020201010710050ea7020f03021602410601020e38280402020110050e9f02072c032e520c1d0207100a050e930205050202010202154801401e0212060110050e89020900000ddb02041218511006040f07030c2448250e050dd9021b0406070419071c040401010406170610050dd30226561501210342290405120603020e050dcd020110080e035b06061b0256220e170e050dc50209000000000dc3022302041f0a0404030102020e0102010510050dbb020f500204050e026006010a050db902121d0202040601010301041402050e050dad020700000cd50202265b03090203180b01480e070f1a0b10050cd30201080217035b100802672901020d130310050ccd021001030105010406241a04060504040a020602020402020518050cc902161f030101482409010d0d6c071e0e050cc7025c0a02250349020c02390a050a000000000cc1020a0215041902100204010a050cbd02071c4402024712060409010f0c050caf020d01560d03440612040a020d0c050cab020700005e03030403032208060a0404040206140405120000001c24650205140d0324271c1a0f010e03e1000718010f13720a220201422a021206040402011011000b0188010bb3020514050141020202182f130702100203010112050bad020a61050c025b0d0108050bab022732040102282a07071608030104060510050ba7021742020203162a0a051102080803030110050b9f0209000006020a0a02071802012406080c0b62000668010605050401240f120800052801060a02020402031408000e019601db020a0407041b0a07030204080402020211000601cc01d7020403000601010215020514090e010110050ad102050000040506127706205c150d0b0604031f00062c010405010406030302012105051e031e02021100072c012a660420591e02070f04020204010e0f00062401060a020402021a0b010e0d090e0c0604011212001172010a91020b020401020101021304010a0e0208060204020114050a8b02340201030101010401040101061207040204090c0402040118050a89020715330d060203170138100207010a02020112050a83020c021307470117331805090402030e05086100170101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block45 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨337,2,false⟩],489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      27 337 0x5df0204060d0607042023011404020f000602b701120505dd02030600073201cd020100000909030b010b0103012702060701361507081003141a00084401c50100054401b9010008790105a5020b050401012468040a0f532403200101100505a1020300000181100b022202410b06021c030905012b000901ac0105a10201000005850254060b040324061d04150304010201021005058302052d61020504021d05440b04191808020102120504000004fd0201000004ef3d00097301e90208050701080b150f0f1101020d011206100502000004e1020e04020302091b61080183100315080302100504df020300001e0d0b010208010401012b0a0e2603051f03020703041600000013081008366c280e0f01a8210d1d0a0201105f0009300104df020100000106008104d90203030208050102010101041f01150e1009040702140504d702032700310101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block46 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨337,2,false⟩],423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block45 (.nil))
      25 422 0x11010c046c665b175212082416200c071011000a35019f020f01140e086e1808023c3212040d0e05079702030000021a1c160206712d020b1508466c02042e03122b00094d0107950219100f046f0209173e20141c04010e05078f0203000006fb020b0c05256b0111374506150206050e0506f7020300000e0509201b0a0201a0270f5c48060b13131044000a3c01eb0201000011200201060234022e07042204020705101600081e01d5020100000a0e030408291d330406250703020e14000901c40106b902060a0c0e136f0420660811120c0506b70218081a06046c6c24040903060e010e0506b52600053001ad025204030404040502190b140c04120e05100506ab02570802020202020f180e1501031f0201100506a90205000006a702010000069b0201000005fb021306040602020104103102010e0f0602100505f90206120302020301031d0724020b02090202040302140504000026080203010314120b0538060e08060b0602120000000601b21505062d694d121c02020c01900009220105e702050d0324481b07021b60150d02130201100505e302031900290101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block47 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨337,2,false⟩],379,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block46 (.nil))
      19 563 0x3c020c1109020202023609230404041e03090803140006029b0101075301b1275a16144e02020101010e10000b029e010a9f02211e5d08070a1702452a0a120401010110050a9b0202186305250f4629010406170c050a9702644002040324180c32130331010405010206020314050a95021a010501020202140a1d01040602180b10050a910209000009f3020b02060208010a1f03020608050f04060419120509eb020300000c13060801290c1506440701060184000602db01067101b502046d0f0a230b6d021701040303010e0509b102060806050502020202190d3e02050e0509a90205000008ef0208030503082f0c020c0603030501100d100508e902130f030b021809011a130d0c02010e050400001d0915070101020130070d27150112030702046900076101090211080c02020115460f010101260c04011213000c6301cf0222018203177b031504040202010c0508c902013a050a0141044a274d1d010c0508c502050000040b0108010401010101110322162002300202013c00061a011a1001010b05010404010101300635071e0806051415000b019f0108970209021902097c0f511f01040915030e05088f0203000014130b02010751041124010704030301102a000a3601db025908010504011c08120709010102020a1205120507d7020300001c0607042a019351780824181408010e2c0009340107cf020f050c01030b150104190b030c160e0507cb0204051c035e0a0b1a084a1c0a0b01021004011205042b001d0101000100
      (by decide) ⟨189, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block48 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨337,1,false⟩],339,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block44 (.cons fangRankSevenAnchor315component_10Block47 (.nil)))
      21 1230 0xfa3020b04022f07150604040404040f000501dd010e16020e0316050f9f022412070503010224120404070501040b01071c00050988010202040c060e04060520050f9d02040803060e21018f030a0402013402019d181d0712050f8d021b020201b90f040409385a14280a1c1a0310050f8b02093e000506f501830202082309030613010602040a07120e050ef9020103070e0c0901590808050c165e2e02020112050ef302140809290c080b03180d0a3700070780010ee5021604263b0202040102031a040602040b13000507820111070a36722b05020f256c3609210b0210050ed7023103040303171237020103010101250604260008079901d50206041f1e04771a3116019012130b14040110050ed102081702010234026c14190801347002323002020314050ecf022b09241501021201040c060b022201010c02020114050ecb020d4b000505ed01c902011c0a4811080506071d6c1211020e050ec50202031a0c4e15076e29191f0005068a01b7020500000df70201910105411405010a0101010401050502020408040609031118050df1020d11091c04019304010a2c02086c0222123601120504000000000ddf0205061d68040414076b0c011a0a010e050dd902250453100104030101036a320c04060110050dd302190504200d08030803010d07010a0206040112050dcd020b041510066104061311014a22180402040312050dc5020900000ced0245027d14100134026a0d131a1a0a100110050ce5023a040204020101081b190e1d05021119080312050cdb01ca00060396010cd7021304024f120803141046260e0408060510050cd5020b030e0203021011041108010703021a020712050cd3020206020801040201010d160207080b08030214060204020118050ccd021d0103021f0401010e0b010703040207010a020b14050cc9021a0b010a32030503036e000503dc010b02130512050cc702092f540d0803600e021e0e06080b0e050cc1020d00003e0c071901033305101101060204040c02220601143400051401020d011f01aa0d018446090d1e050c0f000517011801102313019f07210f6e1d18032a0a011100060189011f170106020302023529060801031b050408120005039b010515012b019016040b1219010167233718010e100015018f010bc702120902150f6509000501ae011e030348062021010114050bbf021b245d0c02180d4802040419210301011005040000018012060a1a1b0a1d060307022a0404031035000937010aed02245d08020502070b5836080802010e050ae5020e0b071c620a1905060147180f0b0104080b12050add02052e00120101080285010f8102060627025d0e255119020b1a0c050ef9020b0401050406090101240f04030303020225000501890116010b011a050ef3020d032451160103010e01820d1104030e050eed0207000000000ee3020301020a08063a07010518014810080110050ee102370402020101030202100807060401040101020c040716050ed702070706123a0e0214025a06010c050ed50248246800050301020100051e010701010202020600063601d1022817040005200102010200081a0103010d010116050ecf0211070e0a0208040312000501010105020406040600061b01cb020902030301030219010204040102040603090902020116050ec5020f1e00070101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block49 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨331,1,true⟩],505,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      23 1289 0x5cb020003fd1ac402b914d0a3bbbf0cb095a3d906f08be99502f997ad8901e2a7ce9f7ddd8f834bb7efb519a798a51992cfe70fc7f0c107fd81dd03cedef33f000503d90191edfb47fdd9060007018901a49f06aec903a1c508000c0189011907e107ab03fd070013018901ca010005018901b5020004891ad002b9158ec2fdc30cd5c1e4f50784ebd4c1038289c8e501e7d2c5a30180d8c2f74d9bc1e119f3c79119dec0cb330005018901d197db0597faeb03d9d3a701dda8f90f0005018901d6f51fceff12fc990ac3a306aec903abb111000802d0010a01890189010013018901b40102000005b10200048b1ad202b91598f2f3990cdbdec58f0788a6a6b30383c7a2df01e8c4aeb9018197e0f54dc1ba931a80a4a319eb93b139000501cb01d5b6e10599d48703dbbc8501ddf1ad0184e5af49fb8f1fd9ab12fc990ac8b906aec903ad8325000701c701e726e517a31a06000501c7018b01001301c701b0010200003f0501020d0c1302020103030f040e00000002030204011c0005078a0102020f0402060d0305150301160d0007160114010106732414710609090f030d00050391010a038e019d1ae402b90d93e1a6f907a7b687b50390f2cca901f0c4e0ff0185d0eee35096f5d51af2eac51adcfcc72a00057d01bd99fd03ebead3070006049001f8f14cc0f90500067d010af6ff06aec903bbe50900127d019d0100137d01930100067d01a31aea02b90da6b7c7c707b1e5fd8b0395abda9701f39a9cc101878ec8dd5188deeb1b9981fb1b82f4f92a00057d01c99ec303f1a4ed0700057d01a5e1cf4dadc70600077d0186c106aec903c0db028fc30b00057d0126e50200087d01a30100127d01058b010100000004ad1af402b90dc5c7a8c907c38b96c5039ce09bf901f7d3aaaf0189caded352c6b8e51bd8d3d51bc292f70fc7f0c108dda68d03fab0c33e00050197019fcecb4ee2c9060007019701a0af06aec903c8f50292930b000601970195010008019701ad010013019701fd0101000007020103011564161c09621c12010e14000a03a301f7020004b31afa02b907cdbb8c9b03a199a9e701faa8e5f1018b88b8cd53b8a1fb1bfeeb8b1be88ba92900057f01aaa3d905ccc8cf03ffeadd0b00057f01a1aad54fcf970600077f01aff106aec903cdeb02958d0b00057f0127cb0200087f01b30100137f01f60100057f01ef020004b91b8002b907d7eb81f103a5d2b7d501fcfea1b3018cc692c754aa8b911ca582c11c8e83db2900057f01b780eb05d49a8d0485a4f70b00067f0186df50bbe50500077f01bfb306aec903d2e10298870b00067f01810100087f01b90100137f01ee0102000004ed020004bb1b8202b907dba5d3e303a79091cf01fdf08ac9018d85b0c554d083c31cb1dfd31c9ad6c10fc7f0c109bb9ff105d6dff704878dd5029cc6f701a3d08d50dfff2ca1e512fc990bc4c906aec903d4b302998501a2f555cb289317a31807e107ab04bb02cb02bb02b9693f2d23150f09070503011104ec01020000020101020219411d500906040c0000000601020302100701061012090c01a10009019b0104e5020d0101060c051c01080504df020e010101090301030f09010205011e00055001040701010101010d0c060e020c00051301d7020f030102060115070309020101010e0504d1020603010201020101110504180c0504cb020b000004db020301020101010b050c01030408050e0504d9020102132c044902044700050f01d7021004050b1803010301010a0504d102071200290101000100
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block50 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨331,1,true⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block49 (.nil))
      25 1562 0x787020003bb07bb02b911f9f690a90ae2e0bcff07d8e9bded05fdfcdae303cbcae9d502c8a394cf01c4fbbfc9019998f8c76db6b1c541d3eac3168396d315f1a3c114e9ef9107abdcf106f8cfdb0392ded552000501c501869fc73ed2ff06000601c50108f9c906aec902ebb309000801c50133f5189d04000501c501bb01001301c50107860103c90201020404020a072d03102004100404020201120503c102050000031c015b052a1b0910030a2b000a02de01ef020003c105000501b0019985f1ab0af5b6ddcd07e694e7b70688acd0b903d1e7c9ef02ccdca2bd01c7d0fb8b019ba2c3a56ef48bbf42c5d3d916a9ae8916979bf3158dfce307b8ba830784d4a1039898ef47000501ab018888a53fbfcd06000701ab01898b06aec902f0a908000801ab0134cf18c704000501ab01c12002001301ab01ee0102000010010804150c03691f083f301b0513000501ab010b02e201c901000501ae01c2c5c8830b8ea9deb507f7f99eef069697988103da8df4e702d2d38aa501cb989fe370f183b743ddb5a116dca2d116c9e78b32000501a901c9b69b03000501a9019fbbe703000501a9018abecd40d0b506000701a9019de306aec902f6f108000801a90135c718ff04000501a901c91f02001301a901d101000504f1010201214b0b192004670506150801011010000b09800106c5020003cd06000501b401d7a5b3af0b9ae39ee90880ebbacb069d8cbbe502d5cebe9901ccfbf28f71efbfb344a9a68516f5dcf516e38cd72d000501b401d1f4a703000501b401a38da303000901b40198e902000701b401a88f06aec902fa9508000b01b4019b01000501b401cd01001401b401c401020000050a0102010301180513040e07120005120105050501030101013806020406010e0f000a07c70103cf020005018a01e1d5a9850ba0ffff830885a4c8b906a0c78dd702d78c989301cdeddba572aeddb144cf9eb71782ba8716efdfbd2d0005018a01d693ad030005018a01a4f681030005018a0184e5af41bd83060007018a01ada506aec902fbe7028fc301a2f55ac136a719a9140005018a01cf010014018a01bd010006018a01d307bb02b912f6b594b10badb9bfb7088e96e49506a7bcb1bb02da87cc8701cfd1add173ad99ad459b8f9b179bf4ab17898589330005018a01ded1b9030005018a01a8c7bd030005018a0185e9b54285b7060007018a01b7d106aec902ff8b028fc301a4975ac136dd19c5140005018a01d3010014018a01b1010006039301df010005018d01b4d4d6b50bd2e680d308a8edb7a906bc9c9ce702e2f9e7e301d4fca4d576a8cda146fee1c717e8a39717d4f5ed2d0005028d01f88bdd030005018801b3bbf103000501880189a1c943ded3060007018801d6d506aec90388f7028fc301a8b35ac136a71a99140005018801df1e020012018801068f0101000005fb020003e70c0005018501de94ad8d0bebd981bb06ca86e4af02e8f0cfcb01d8c3c9ad78a5c5994896c38f189b97df1887c1850fc7f0c1088987f50597faeb03badee901dda8f9018bc78144efbb430007018101ebad06aec9038fbf028fc301ab9b0e0005018101d1010005018101e71d020013018101fa010005039a0103eb07bb02b913f2f498b90bf892c1ef06d0fc889302ebec83bf01daa79bd979a4819548e2b3f318b4d28318a0e6d12f0005018101d8f48b03beb0a50700050181018cd9dd45b7ef06000601810109f5d906aec90392e3028fc301accf6e8536a71aed150005018101eb010014018101f1010100000003f30800050198019cb3ef910c9185c2d706dee6cfdb02f1e2eba701ddeec0b17ba0f98d49fa95bb18e7c6cb18d3b1e9280005019801e8fa9303c5d39d0700050198018eff9546c8d70600070198018ab106aec90399ab028fc301afb70e0005019801a5010005019801f3010014019801df0101000002031d38100c04381608080b0c12000701890105d7020003f707bb02b914b193dabd0c9dbf838b06e5dbf3bf02f4de9f9b01dfd292dd7c9fb5894ac6869f198180ef18ecd7b50fc7f0c107f0fd9703c9a4d9029cc6f7019091f147918b1fceff12fc990a94dd06aec9039ccf028fc301b0eb6e8536a71bc10cf707e103f71c02cb02bb02b9693f2d23150f09070503010e05d601020182002b0101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block51 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨331,1,true⟩],401,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block50 (.nil))
      16 1729 0x1b025a05052426080a050a000602d70102040101022806080802020404010e0f000c02db01fb0200039105000502db01a087e99b04000501970106fbba9ae705000501920103a081c89f05000a018d01018ad5edb505001001880112ed8fd30fc7f0c10800380180012101001302d701fa0104c10230e097bbd103910c000502d701e084d8dd05b5ada38902a993b3cd01b2a59efb6386bbef3bb78aa913f7f2d913e7d8e306d2d0f306a4aff103feb02e000609db01a0effd48f4d32ca1e516fddb088cfb07daeb02c8f9028fc301c5af6e8536a71c990fd507e1039127001402d701bd010400001b4502010211030248060d0611000602e7013f040108131005040a0f0a0b000514011608040319056c214b201f0603010e0f000f0f9f0108bf0200039906000502ba01c9c7bff3040005019301078d9ed29f050005018e0103a8a7f39705000a018901018db7fbdd050010018401139da1eb0400380180012001001201800108be0104a30231dcd6bfd9039907bb02b909f8f7d9c505c397ead102af8a9bb501b5ecc3d36583b3e73cceebf114aae7a1149aa3fb35000501b601e3cd8b0488c7ed02a199d901a48ae54aaeeb2ca1e517b8b308a1d307eec302cfc1028fc301c9a76feb36a71ce10ffd07e103991b34001201b601049f0200050886010206141901020209040b010c000000360d010306070c060a05120a0c1c000a088a010601940110fdb78ca10a9887bac707a3bc97c50f000501850103b2d7e8ed05000a0180010190f2cdcf0500487b0114088a01fd0104890232f8a5a4e303a30c0005039c01d4bd848b02b6bedd9701baa5d1c167bfc9dd3e8cc5eb14eab8fb14d9c1f91e000501bb01f8e8a90495a4ff070009039c0197c92882f712fc9908bbc106aec902d7db110011039c01a3010014039c01fe0103000004020506010301021c13030a040206011016000905e50107f3021001301028080a0708050003a510000502f80187e781f70a9ea49ae107a7f5a5b30e000501ef0103b4e1b3cb05000a01ea010191cb919905001001e50113e5bd8f04000801e10106ccbf8504000502f80197eae903fad983070005088a01fedecb02e9f6b902a9d7e5029cc6f70299bfd713000502f801b2cea301a8f3810184e5af7fca9978d2935eecfd4cc68f48b1a53bc4e138f4cb38a6ab2ca1e52ac3b3289bb11fceff19c2851890b7350006019101088c870885bd06aec906a9b30682a30f00060185010280e101cf9b01a2f5019a8701948174af11000c77014001001302ba01f1013397b585e50707bb02b905d7f7d5fd02b7fcb79101bb97bad767fee7db3eb2be9d14f7968d14e694df0fc7f0c106fd87af0497eae937000501b70184e5af4cc68f289bb112fc9908c0d706aec902d9ad15000b01c301a301000501c301a51a02001302b901f90104000007bd020003af0b000502e001bbd6cea50abdb3fbe307be92ead905e99cefb703bf91a9a118000a01ab01019585e38b05001001a60114a1d3ed04000801a20106e0c6cf040005058e01a4c7fb0486ddc9038eb08d0387eaa102f2c2eb02b0e0ef02a097c5029cc6f701dda8f901b6eda901acf4c32b002876012b01001302b001bc01000502b001b383eaef03af06000502b001bfb0f8f301bfd0c8c56abafdd13ff0989715b6e7e715a5b2dd19000501ba0192a2cd04a4c7fb02a097c50b000501ba01aeed2995d312fc9908dac506aec902e1c711000b01ba01c901000501ba01af01001402b001de01040000260302010103180f0205010413030e000000260103030306110b0e03030c23000e02ae01b101000502ae01c686c3fb0ac3d0dbfd07c2cbf8c705ecd7c1a903c19af3ff18000a7b010195dea6d505004876011f01001302ca01b30103df0234d293cbf103b107bb02b902c0eed2ed01c0c2b1db6afa9bcf409690c915c3c4f915b285c32a000501bc0196c1d304a78de502a1c2db0184e5af4eddb329ae8d12fc9908dfdb06aec902e39921000901d401ad17d703000501d401b11902001302c501d9010300000607010901071318070508050c000000040102010102270307030c0306010e24000a02a4010601b00111e596a4fd0ad6a6fccb07cff7a29105f787b6ff03c7b7d49902c5a7e0db1e00050192010197e7f1b3050010018d0114d1e68504000801890106f0ccd70597faeb04aedfa30490ae81038f8d99038eb08d02f9b3931c002c710126010012710107970103cd0235afc2eef703b707bb02b901c397ed9d6cb7f5c94187f9df15e9dcaf15d7fdf50fc7f0c107a39ee504aedfa302a5c49d018584b34fe98529f7bb12fc9908ef9d06aec902e88f028fc301a2f55ac133b918810cf707e103b71802cb02bb02b9693f2d23150f09070503010e03cb01037500170101000100
      (by decide) ⟨200, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block52 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨331,1,true⟩],361,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block51 (.nil))
      18 1399 0xc080101010102020c0406120404160110000605bb0107030105010301020102050d15020101030101020c0b1617000514011315010101481006022a1e020d0a0e0f000f0ede010c97020004001001970106afefaf99050006019201fcded1e104000a018d017ef4f0cb04001001890111a0c2ad040038018501200100120185010c96010693022ccf8bcaaf02ef07bb02b90eefd998e508f69bf5a304fac8b2f7028ffabab301a396a3855ad3be9136b28bd7129fc3a71290d99d068ac18d05e0968f03d38dbb0283c0af0184e5af42ddad2589991584a507b58507879502ad87028fc301b4d16e8536a719e70eab07e102ef72001302d001068b010400001a0202020204131b020a0805120006058a0108031901470111062f111b040c000e09eb010bb3020004001001a00106bd9ad8e3050005019b010382fbb1fb05000a0196010180febba905001001910111c4cfff0fc7f0c10800080189010597faeb0400300185011309eb010bb20105dd022dacbaedb502f50d0005019e018ee8f9e70988f295f10584f8a8cd0294b3c8a101a5ebdec75c91988b37a3f4ed12c5dadd12b6d1cf06979e9f05ec9ad503dadef90287dfb50184e5af43e8ff25d6e315b0a707c4c70795f702b1fd028fc301b7cb54000501b5019d0ec907e102f507001402ba01d901040000051542040203130401400a10010301021016000a02b601df0200030010019c0106cac682ad050005019701038998929505000a0192010183888687050010018d0111e8ddd10fc7f0c10800380185012101001302ae01de0105b3022e89ea90bb02fb0c0005019a01adf8dae9099bc8b6bf058fa89ea30298ecd68f01a8c19a895dcef2853895de8312ebf29312dcca8106a3fbb105f89f9b03e2b0b734000501a90198869f44f4d12ca1e515dca907d48907a4d902b6f3028fc301bac51b000501a901d30ee707e102fb1c08001302a901af010400000b021a14020203090302050311000a02a9010aad020002ff06000502a601c2d8c695040005018f0106d3b89e89050005018a01038daba7d105000a0185010184b98d9b0500480180011f0100120180010aac0105a1022ec889d2bf02ff0d000502b601a881f6f305969dc287029be88a8301aaa4ecb55ecdae8138e1cee71385acb712f5efcd06acb9bd0680a29f03e7bc8b2f000501b60199d3d345d1dd2ca1e515f9d507deb507aec502ba97028fc301bcc16e8536a71af70efb07e102ff27001302b6010596010400001702100205010f0907070a010c13000a02cc010601a4010fe1e8a797050005019f0106e0e3c7d3050005019a010393c887eb05000a0195010186c2d7f905001001900112a4f4af0fc7f0c10800080188010502d101ef8dc903d497a307002c0180012301001302cd01e90104f7022fa5b8f5c503850c000502cd01bad897c105a0cdb7dd02a0a197f101acfaa7f7608b87fb39d3b7fd13abc3ed139be7ff06b996cf068ca6e503ef8dc92f000501cd019c87e146ddaf2ca1e516a5d707edf707bda702bf8d028fc301bfbb1b000501cd01ad0f9907e1038507001402cd01f4010300000803030404020629090501040403130006140101021102074601154c0c070302010e0f000b02a801099d020004000601a001108ba7fdef050005019b0106f2c7ff8b050005019601039beeb2e305000a0191010189a4e6a1050010018c0112d586c70fc7f0c10800080184010597faeb04003001800122010012018001099c0104d10230a1f7f9cd038d07bb02b909d3cb98a905aeb7ffa502a697ffd901b0c1cccf6287fff33aeb99c513deb8b513ceb39706ca92e7069caced03f9a4f1029cc6f7019fa2c94897c72ca1e516e0af0882cf07d0ff02c5d5028fc301c3b36e8536a71bf50fc107e1038d1b02cb02bb02b9693f2d23150f09070503010e04ce01040184001b0101000100
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block53 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨331,2,false⟩],503,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      28 350 0x106008105db02060303030202010201011601180e010b100505d702030000080f0801041013012102031003010e2e00050199010109060a6e120204662d12100c0d000a018901cf0100050601b901000501e001b50202183406264a0a04040201020c0505b3020300000597020a04010153264b0e03050a0505950219013f0903153e071102050102010e05040000058f0201514b1c08020d0502030a05058d0203000011040a01245f0c011e0624400d200e0000000401060f05105613276c12050a0270000c018f0105810200052501f9020903030203020116021701010306030802010101140504f70203000004f32000050601ef020100000402071701061b240f010a1000084c01e902080201020501020315041407090403030105120502000004dd02010000050807010202081a070f1a190c010e0000000c050306051e0664081701543a0d0101104200090d0104d7020104002f0101000100
      (by decide) ⟨251, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block54 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨331,2,false⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block53 (.nil))
      21 402 0xd0705050501080f0629020208080b0110000a028901078f020712040246020a26260a020214010e05078b020300000a131b09620c14020e36381a020727000902a001f7023a020203020201020f091a1004030e0506f3023b0b0a0e11090d0209010a0506f1020500001c080304020201030101130c0401130b010401010210030905021a42000514011a050302240902120501011c02070e0f000a7c01d90217080201010d240315010a0506d51000057e01cb02100503020118010f04050306030604010101120506c7020300000106008106c5021d020203180e04040203070309030e050200001e0101050516020b150f010317080201100000000205040103021807040203161015010306011200005f00084401b7020405050e03014a60021402010c0506b5020300000695020301040c0b4b0414470118010c0506930203000009020105040101110611202201020e3c0007390106810201000005f702075d1b0241070c0804010a0505f50203000005e502120801010f030501170a030604030e0505e302033200290101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block55 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨331,2,false⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block54 (.nil))
      17 478 0x20a011e662506056e1804070c0d00096a01098702081d430711370c0e021103010c05098102011747030e030403551d000502bb0108ff020500000c16020401011e1b0e01040e0101060b10000000200c0402010213121407091b0406280008160126020a02073f0404020b01080a010e000011000a018801c90202050f070101019012080c08030c0508c5020a0616000501e201190c090102030c0307100508c3020c020402020101020a0b0111020102010106080b140508bf02070000031a0b4e1e15086d0a0317070c00000015090301030a191e07031203060104024a000818010c06014b01315f2e170322041c030103100000130008400187020204010410050f0a0c0305050e000501d8010e071f1e010103080d030702040d00052c011a0c06050103010617071a0701180701050212130007160108040710170109180302101002010e000b018001fb0212040204250401020d0704010c0507f502030000051202060101010101041f012103021d01020201142b000a4b01c50201000007bb02030104010115013b0f162e16060e0a01100507b9022106020304081e05050207040702020110050400003a02010504062018010b0202071a0e4100091b01079f020c09034602024609070b15010c05021200190101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block56 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨331,2,false⟩],369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block55 (.nil))
      16 424 0xc2f080161060523017b03010f030e0f00061801101448190402020322024d1f03050c060b1212000601a8010507010401042a0e06060204040202020209030a07161600051e01500a02050104010302241801070201030606060604040201181900051a0132040206040101022402140a01010202080309111415001502c8010bc7020802050e5244160501020c0604010e050bbf021f430302100830022c0101010c050bb302050000091b0801630609562a0705021c04023900065401065001ef023e0403032a060401010808030c050ae5020300000abd021c020402020201010201010101021006140202060809010118050aaf0203000004240751100b24362d0b0b040d050101104a000514010a0c0804040a02093203060a12010e0f000c5901f7021c02612e0b0f020b0304010102010e0509eb02030000060304266b1e4d0b0912060d070604011000000015050c0603020401030e13150c280e3b000712011503010103081e14082d0a0b000b370109a90208020102170330090807183414020a080401120509a3022b0201040f031901020216010c05099d02052c00150101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block57 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨331,2,false⟩],333,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block56 (.nil))
      18 1228 0x14b90211130d03020817080406030202120f02100514b10218050d02120520041504030504070301100514a102061e6a0f100e591908060e070c05149f020101200301610b19075e25020f010e05149350000602820113ff02030b0a020154020a471502030c0513fd020f1601013a0b0f0c243503022000054301f70204030908055f01012d1c0b010e000602a70113f502000501f9012e01012901010202011a0f0601260a141a03160513ef0205090312064a0c07311a150102010e0513eb02021803024a020d024f0414010c0513e3021248060d0507550405030a0513d902030906074701020a052b23030a050359000503810113c70211000010d902360e0509040701040404020102120a020203120510d302040423045d0402270005049601220236260c220601140510d10203022d1c1601080402030a0510c1022505260605070104010905040c0204070103120510bf32000603f10110b5021903180608060404020802090c0510b3020e0802380f01022e26090f0604010e0510a902210602051e0201020203010233000601010101000b01010201200510a70205010402075201030509550c08140005049e0110a3020a05010f0503023016010102164602071101120510a1020c4d01010101193b030a18010c0510950201080e010543043f230d0c0137000517010f00001091021d0d15150c0c0c03010121050c05108f021f080408020c13061203060102010101010412111405108502071312530e0604492621011709050e050ff70207000000000fef0220040801012f0101010c08025700053b01ed020a1305410401010f460c0c00056b01eb0204040208060840030104040a3b05281100064301e10201020402130447020316481602010e050fdb02030101011204023e0404021206320a0c0210060114050fd302070201020c04063e0401021104065c02020112050fcf0210163c0302150a241d0718010c050fcd0207020f014502060d06062c1b0104140110051000000f8f02260d03240f030503010301010101020e0c02020714050f8d020c047b0c0305021b761410010c050f8b02120f0425090103010601040105020214010c030214050ef9022d011305010112120219040102010102020408040804040118050ef301cd0006038d010ef1020609011602390805011702540a030e050eed02072f01220a041a022c1121170c050ee102010414063e3a1a1609020c020c050ed7020101020102123f080518320229060e050ed5020403021440040102021702481501020110050ed1020b00000deb020902226b03021d054d0c1b1604030e050ddf02110306013f040401130101060602020110050dd902080b20650204030212124a3b0104040310050600000b03345c0a0401041109731e060101b1000a0184010dd3020c020301020202150207030501020202010101020808060118050dcd02220114030101060b0604090d0c050dc50205130543010302011404320c041f0e050dbb02060c1440164a140a04010a050db902090000140105290f050a0202021003030d010110670005140155110204240e0c02040c060c04070e0f000d53010cad0226040202021c0d010201031206010e050cab0261020203020e07421b050a050ca3022b03260c30160b01030c0a050c9f02050a080119021008021002030c050c9702094600170101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block58 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨331,1,true⟩],503,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      25 374 0x12090904020401011c0602190a1103100101121300084301dd020407090201050f031c070a040e00050189010502cc01160305011e0663030212020c77150c01100000000704030824500e0e6c2310160c21000901e50105cf0200050601b90201000005b5020d1e03130903040d04010a0505b302030000059902090e0d0111020e0308050a0505950206060a02300401040201040401040e05040000058f02080159051e4803080901010101010e05058d020300000602010102021015120d08031206050210000000020608020121036a020301821c0c080e7c00050101067301000005810400051b01fb0211090f1a0a07030401010a0504f70203000004f30201000004f11c00055001050105010301010918021c21030604100000001301061e580f04011e020424291a230710240009440104e9020d0602041801150204060201040305011005021600070a01df020100000106008104d9020c0b02301404540c0407010d0c0504d702031e002f0101000100
      (by decide) ⟨251, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block59 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨331,1,true⟩],441,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block58 (.nil))
      21 445 0x15020b0711090b2301030d080109020f0005140117030c0a122f04020f0604030303030110000a019b01078f020e0402150201483033160a05078b020300000e010406010a0e040626030601021211102600086e01f7020c0a060425050101030904070e000501d601f3023d04010401010b010c13040a010a0302100506f1020500001b020d1d00050101011b08281a010601100000000a1a0211012007130e010a1700071801010308244e08161c0206422a060804131011000a4e01d9020d06010102030c0c110402010307020404020102140506d50203000006cb021d030c0b01070c0e0502040202010e0506c702030000040d0a1e63081e087c080c010c00004600087701c5020b1501024604080e2c1f0f0401020e0502130006670106b9020c0703030e0307150212030301010e0506b7020d04040201010a0c1d0709060c0506b5020500000695020b08020219070b08140101010c05069302030000340209040201011a0307012301021603010205021456000741010681020100000106008105f70237040204020104040e05011c0c020205100505f50203000005e502050a104103040612481004050c0505e302033a00290101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block60 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨331,1,true⟩],391,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block59 (.nil))
      18 507 0x11e0314491e060190020c0b0209010e10000a5201ab0255030104020e023130090a0509a9021305023c0902170248050b0202050e0509a3020b0c53041453070501030a05099d020700000d0608010218080201571604018c0222011048000948010989020a0701020201010611130603110202011005098102010301040222080402090c040c0508ff020500000b1f010101591005244e1e06080f010402011200004100086e01cb020d0518481501025c01040a0508c9020401061107451b340f01061204010e0508c50212060202010101051e09030101090d010101120508c3020b03040402010211040c1b0202050101100508bf020900000f0c15050258090b2202422a03091202040112660007370108890204020b01100c12020a0806010c050887021a4d130143100102060402010c0504000007150f64770522150c010a300008019901fd020b0706180a0b01060606030302010e0507fb020f03010301010101100601010b05030102010a020d01160507f5020500000a02081a096c26630306020c03080b4200074d0101060081000007c70201000007bd0206020102021808021008060402030e0507b902070406010302010102220c0d0502030210050400001a010406010503070b0e022802200201104800071d0107a1020503041107301802143a100301060e0110050216001d0101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block61 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨331,1,true⟩],369,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block60 (.nil))
      16 311 0x1002190b6105010401115b040e140b0d0a0112130006130101870901013c0705261e014c0c0d00062a01296902032002421a0d020f12050e0e00067a010572110e0571051a021605010501010f000660011a06040204042a0a1107130d02010e0010001201e9010bc90207224503020640040c0818010c050bbf02090215054502170133090f170c050bb302050000071211014d0c0e07216d08060a0604031039000976010af1020a01021701300e09011601013b160f0110050ae5020300000abf02090718300d04040201184802070107010202020114050aaf020300000505016c021f2750021305034600062601030709022967483c32060d0c03010e0f0005120114020c041705231b0402060b0c0d000f280109f9020406011104033018040f054703070f01100509eb02031900110101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block62 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨331,2,false⟩],489,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      30 395 0x5fd020815020103030101071c0108150601031c010401140505f91b00053201e9022b63090e0a76050813070a0505e7020312000601ac0105e1020a04090619150f0e010a080202010e0505dd0203000005d502190202020316062e030a0c0702030e050200001e010131066c1c140204360181210204022b0412430007460103040a2d1d13200d080a0304100d000901fc0105bd0200050601bb01000548019d020100000f040801030c0203060303250a023a010a0b0f0c0601160000000812020c0a0401010114170b21080c01171e010114340005010106420100000593020100000585020c020203010202010101170c01100d0a0c13020114050583020b03010517600e0505018d200201020e3400054101fd020100000106008104f70b00050601f30201000004ed020802042866076c040c0e28030c0504eb02080401060208020501270928030804040104120504000004e1020a240b580631700d08010b010c0504df0203000004db02020903010301246b01246f150b020e0504d902035e00390101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block63 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨331,2,false⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block62 (.nil))
      23 488 0xb05043005010184130b171f01a512150c011200064b0106051f010a0209190a0a350102240e01010112130009330108870205050b281e040b010404040901010e0507fd020300000c0912040504013c1e1201020d012403102a000a4801cf021203080106010101142a0504040d0f020203120507cb020603215a0a294a28020b0b0604030e0507c70205000014150502044529021203180205010e00004000082001c5020100000d0c0c010504010501110412083f0c062003121800083201a9021004010f0b02096e20023c280a1e0203100507a102030000130a01141b0701930d327e2a0313210e2a000701f701079702050d080801020c0f080f1602020915010101120502000006ff02120b09011c080f10060206050d0b0e0506f72f00055501e10229016c1d044b0f15061f0a0506df020c020501265038084c1c11180c0506db020312230169050e1446111502160a0201100506000006d33900054f01cb020207192802050514030701010c0506c70203000006bf0232040601090224210309120405010e0506bd02020f01020241094833431a23041d0401100506bb0205000001050081069b0201000006870228015102191656241107020602010101100506850212021a090248210102021c5c0511180804011205068102057e002b0101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block64 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨331,2,false⟩],375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block63 (.nil))
      16 460 0x20f060702012e0930020216021606020201121300095d010b830216264c0d08284d2606080a0605020e050b810204040602060101041c051f061208090210050af7020500004a75121b01d80714030e040202013c000739011d150507243513020404021e0408020910000f5101cf02010000161f7f0310020e01e10803011011020e150005180114022a7c210204090101366a3b11070910031213000516011a0106367c170e34782b0214120c04011011000d029f010a890208080303050108010124190109030c050506020514050a8302050102023307070302020d1601010e0509ff023204080c220e050b040a060808070e0509fd020700000e1d2f076c1d16032501872b01021222011057000901bb0109b902043c045c09020203246c030b0b090201100509b1020300000995020b040e0203021f050e160e0802030302040112050993020f030701010202020101010f2613010d13051205098b020500000a1f060402010118074903011301020e0e020201146400074e0108d5020c01041607081f06030b0a0208030e0508cf0203000008930215090b04640473260c0a060201040e05088f02080909030103020101081c2004020b02150112050889020547001d0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block65 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨331,2,false⟩],333,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block64 (.nil))
      21 1330 0x14c30251011502060204030208060101071100053701030101160514bd020b0a0f010306014816020b010e0b0b0191100514b9020f02080902060f0e1a06280005049f010f030203000507010701e7011e0514b102180804036a1312016c0320020c0514a102020119010404016a02010e0a0204050159130513080202011805149f02330005028001230711080202030b020201040201010202040318051493020d00001189020f0b370182021e010191460e2a010c051183022944140708070302013a00056f010503010c10010111160510f1020105010a0a0a22019101241010701f01113901120510e9020726000502c901e30201012305000530010403010202060909080402010301160510df02160205140a045d111a08022448220201100510dd021d171602092d000503d501010302010101010102051608160510d9021004025614041c063c2e02020d0b0803100510d3020b010601010121046501040101021c5516071a0b140510d1020b0401010220024f2b10711405060601100510c1021355000501cc011e050304080102040402010101030101030c0301061500056901200510bf020f000010bd021801102610018f03050814150806025a4701160e102000053201b302100801092d06080194050a032401b2240c07100510a9022a0c0402081f0f250d02010407021804040402020201160510a702260c0402350102123c000705ad01010102010903091001080302051c0510a302260f36040f030b060101040a010b0d0c01070308140510a1020b00000000109902018508020a0f1601840804010a05109502590701070202071c0c0e4e00050b010101020c080602020202011a05108f0215130222040f010206010101021f0402020112051085020703020c0c08025603080104031d0406243212040c1916050f40000501f3010fb502081410080a0180110e0102140b1370492410050f9f02019f03380b0c07050102040401020102230801080314050f9d0205000000000f970203080109011a04046404060a18263d1f100112050f8d0208020604012a06030503060201050205020204040406020703011a050f8b0208110405010124020403050102060204020201010304080a020802011c050ef9020700000e8d020430790e0c06010801010a0e01c0240b01040312050e89020106010838018005030906040402010219090e046c363716050dfd02080b01b927040301d4030107240901020e050dfb02144e703310090b0110030a050df70209000000000df3020a1f056104070c5c0d11060325010e050df1021b140611070105020101040b01170e050ddf020b076f07040404061f4c042001260e050dd90207000001910105030301012a170c0d0409040402060b010e100301011802ce000522011a11010501040103023e0c050c0105060102010113010c06080402031c1d00051801250504270b01a30401a12513031109071201101300063e01150f3801820815020134026c3501020331011200067f01050241046c04210f0101340201bc0c0c051012001301de010cc702010301200a06080b0602050a14050e050cc10209060206021705111b07020402210e050cbd021a0b01042c17030101020202020806020806040114050600002605010a010106040401220447020e1e04051255000976010bdd0211070804162208101a0202010c050bdb0208296308018413021002110a050bd50223086a02031c50181104110b0c050bd1022d010a040b032224091c0a050bcf02030c0e0b0b6704011e064a4402010e050bcb025a02060602011c0801022404080a060710050bc9020d6d001b0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block66 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨331,1,false⟩],333,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block65 (.cons fangRankSevenAnchor315component_10Block61 (.nil)))
      20 1355 0x14c102266139680c0c040604030a0514bd0226131816060603040c08020404030101100514b902060b150804030f040402310005089a0101020c05060103040201011a0514b10222042402090e06090406050105010803100514a1020c0602016d0e11040158080f140e0e05149f0211020c1303480b17020e15016c1a0603010112051493020d50000508c40102d1199802b902eeb2c381a301cbc6de8ef77a90ebd5e128fc9f9b9128daf99ccb0dd48ab3db0cf582bee90898ecd29d04c6d8e6c902cacda6950195eaf9bb539efcaf31f8fde910e0ce9910d2ffa305caefb305a3ffb103acf68501eea5910184e5af3da3932285a712fc9906e7bb0682a30294b90280e176bd37a527bf7e000804a801d101001204a80114850101000010df0204031c0604560c061804740418061700051501dd022009070f2d01030201030103180f000601ce01d9020a0f05010504190c010f040105010401030103080604060504021a0510d3020406023c0401050301030103020a020a04040401140510d1022d030c02181140000501d301040101021c0601120510c1021505032c02110503030103010102160604010101140510bf020d0000000010b902430302180a0102040908040301070e0510b302030102030103021404010104034d000501b3010506d1010101020e091c0510a90207060116023a07050202080c320f1b07100510a7020e0d190e23000506aa0102040902040403100510a3020b150640060c040a48090f010c0510a10205010102500d0c05083f1d050c05109502080602080408024a1634131702010e05108f020f000010950244030906010103010104010104070c0209010a011405108f020b0107021b08640502050c163c3c1204020112051085021f05040c0e0e06060c020301010101030c0b070514050ff7018f000601e8010ff3020002dd19a402b902fbb8c08a8701d2e6c085cb7ebdc083ad2ab6fde19d2a94c0818f0e92a9f5df0daff0dd9508be9993b904dbb8d1f502d6b092d1019b95f0bf569ab0a333dcd09511acfd85119ef08705e4a9d705bc88bd03bc9981028d8a9d0184e5af3fbab723a0bb14809f0786bf06daef029ea5028fc301a2f555cb28f316811f07e107ab02dd02cb02bb02b9693f2d23150f0907050301110ff2010200000f930215010604061d0162090101891f0601b5000501ed010f8d020a01060401110c1a060805180402040110050f8b02050e07200e03170b0e1402010c050ef90207000000000ef50213290402020101010e0408010c050ef3021f060103010204040203090503060e050eed0204021a0a075a000502fe010703010c020110050ee1020f0405021703040404030105010205010402040714050ed7020508150101a80d020104050a050ed502040502025c020f091829050812010e050ed1020d00000def020c02225b11010a691e07110602025b00052f01df0205018a23093f0e0d29060604010c050dd90205000000000dd7020f032e0201010206240005180104020110050dd3020e0102040520040102040102020202020f01040114050dcd020c0c0e4104031206281808090f010e050dc50202153e040205600e030104030c050dbb020504104308014a26040202030c050db9020b00003002026c0666020d150e08020604020110000000180c03031e06190b03170a010c7a00072b01250303021e1714040a0e020402030e000615010808021a0a018e01013c141c2004010e10000f61010caf0212080301011206011104051005020e050cab0208041948010411430b160a050ca302051a3a0b010119450309090202030e050c9f020b033a000503010101020b0f100501021002020314050c9702091300190101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block67 (hcut04 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons hcut04 (.cons fangRankSevenAnchor315component_10Block48 (.cons fangRankSevenAnchor315component_10Block40 (.cons fangRankSevenAnchor315component_10Block36 (.nil)))))
      23 1564 0xedd02030604021205010a040204010101010202040606040116050ed70202020201021113020404010302040604060112050ed5020701025b070f05023e0913044100052601d1020d020c0d0248021402480a0408030e050ecf0210020902190404060901070f02010e050ecb02030303011c120102050404020403030110050ec5020d3e000505de011001bf010691b291f705000601ba01eec288af04000a01b5017a9682e504001001b10110a894f10febfe9308000801a9010505de01c1d3f503a1d0fd07000505de01c197af02aaa7c702a1db950b0005019101e882a903000508c20195f1a70300280185012a01001302e501bf0107a1022af9defdc102db0c000501ca01a8caa9eb08cbc6998d04e2ee8df90285e685fd019d8a83cb57a281ff34ae819911c8a3c911ba80b305edb6c305b886fb03c1d3f501f9e7c1018b9aff409ea323d7f713f1c90791cb06d5f9029cd30294b901aae55ef133ad18b30dc707ab02db60001402e5019f010300000ea302040103025d0216032a1d0d060202020110050e9f02160404180806020103010304020101060204030214050e930205084e010403020c0903322804030e0506000000000e8902004f0010019b010695f5c8a1050006019601f0d0bba904000a0191017af093e3040010018d0110b499b70febfe93080038018501210100120185010e8801078b022b99b6f9e702dd0d000501ba01b392a8cd08d1f1b1fb04e6b0e2ef0287a7988b019dfdf4ed57e2b2d934d4d1cf11d59e9f11c6f0c505f1dfb505bc88bd03c49fd301fb9fe7018c81d940cdd523f2a114809f0796ed06daef029ea50294b901abe35fb733ad18c50dd107ab02dd60001302e9010784010400000dbd02183e0302020102183b0d0e0802010e050dbb02170226030101070204060a010c050db902400703600a03070508050dad02073b000502c5011001af01069efcb4f505000601aa01f4eda19d04000a01a5017ca4b5df04001001a10110cca2c30febfe930800080199010502e401c9b78f03a8eda707000502e401c6de9d02afbbe507002c018501260100120185010da50106d5022bd8e6f2b302e10d000501b501c8a2a69108dec7e3d704edb68cdb028aa9bca7019fe5d7b158e3948d35a1f2bb11ef93cb11e0d0e905fab19905c48bc103c9b78f01fe90b3018dcf8d41acb924a6f5149dcb07a1b106e4db02a1c90294b901addf60c333ad18e90de507ab02e1600014039101d20103000026050101010218050b04040b02010902150006160110183c090201021618320c06010102011011000e03af011001dc0106acc6d7f305000601d701fb98ba8b04000a01d2017eb2e8d904001001ce0110f0b0950febfe9308000801c6010503b901d19aa903b089d107000503b901cca58b02b4d08302a1db950b000501ae01f085ad03000503b9019b88e30190839b018799bd6ee1d966f08160c98742bacf3ddce71a00210192012f0100120192010ca701060102040103030f040602090a030e052cb7eee7a502e707c102b90ee7faa2b708f1c9aea104f7fe8bbd028eecf2d101a2c1ab975aa4a69b3695e3dd129683cd1287a19f0687abef05d0908703d19aa90282b9a50190839b42bacf24f5f314c9cd07b19706f3bd02a6bf0294b901b0d9629533ad199f0e8307ab02e77f001303ab010693010300000b033f20251a0a020b09020112000638010f0604010202210d040a020403010201101100051001111205024818570802010a0b00051201141a0901540117180c4824250c0d001302e4010b9f020004001001cf0106bed4b19b05000501ca010383d285f305000a01c50101819bacd105001001c00111a0c2ad0febfe9308000801b80105a3ffb103dbc9a103b9da890395ccb702d3d8f302bbc0ab02a1db9502889abd01f5b28501e1aabb019ec38b2c00280194012a0100120194010b9e01040103020f022208050110230415020310052db6ced8bd02ef07c102b90f929a9dbf098af691d9058688df950294f1bb8901a690f09f5ca5e98337b0a5b512c9eea512bae1e70698cfb705e0968f03dbc9a102a1db9501939e8343f89725df9b1584a507c69f07879502ad870294b901b4d16e8537a519e70eab07f302ef1c02d102bb02b9693f2d23150f09070503010e05cf01040198001b0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block68 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨317,1,true⟩],549,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      24 1294 0x5b9020004ad1abc02b90cfc9e828f079aad8fb3038ba5cfdf01ed96c9b90183e1eff54f87c3931ac2dda31aad96b12f0005018001ebc9e105a6f98703e4fb850b00050180019fcecb4bb88f060007018001e3b9068c8f03c8f50284856fb941a32795110008018101ad010013018101b801000603a001b31ac202b90d8e8f969107a4a4efed038fc6d4c101efddcca7018597c6eb4ff4c48d1ae7a5fd1ad1c1af0ef3d0d708f7e1ff05aea19903ea97db3a0005018401a1aad54ca0910600060184010af2a7068c8f03cdeb02958d0c000501840127cb020008018401b3010013018401af010005039f01a7020004b91ac802b90da080aa9307ae9cd0a70393e7d9a301f2a4cf950186cd9de150e1c5871b8beed71af5ecad2e0005019c0183fa9d05b5c9ab03efb4b10290c2b101a386df4d8893160007019b018195068c8f03d2e1029887019c8355cb288116a5140006019b01b9010013019b01a6010200005e0402252305020112020c0102020e14000a04c601a5020004bb1aca02b90da5fbb0e907b1c4c5e503959db09901f391d08f018789e5b35185f0851b9886f51b81fad72e00050180018882a705b881b103f193a30b00070180014daae9030007018001868f068c8f03d4b3029985019c9155cb289316a7140006018001bb010013018001a4010200000004c11ad002b90db7ecc4eb07bbbca69f0399beb4fb01f5d8d2fd0188bfbca951f2f0ff1bbccfcf1ba6a5d53100057e01949ac505bfa9c303f6aff90b00077e014e92eb0300077e0194fd068c8f03d9a9029bff019de356d728c916c5191500057e01c10100137e019b01010000058f020004cb1ada02b907cc83f1d503a0cae7c901f9f9d7df018aeea2c353a8c7f51bf9c8e51be2eda72f000501a701a8c2f705cbc1e103ff8ab30b000701a7014fc09903000701a701addf068c8f03e1c302a0f501a0c156d729a316f714000601a701cb01001301a7018e010200000f1e1b13052a190518152b0211000603ab0102010301070c36110106184305061201100012000a03a601d11ae002b907d5fbd28f03a4ebecab01fcc0dacd018ca3f9b95495c8ef1c9e91bf1c8798a50ef3d0d709b4db9505d2e9f30484a7890290c2b17f96b950a89b2ab2931295bf0bbccd068c8f03e6b902a3ef01a29356d729d917951807b707ab04d102bd02bb02b9693f2d23150f0907050301110587010100000607020402050201291f321501241a500148010114018e0009028e01058102030d042d03331001040701010f000501830114010005180104010801020109050109000502d401140504eb020404010101011301050703010a0113000501e401e902010102011023080401032d040b04010d1200057b010201010103080520030a0201103003050405120504df0213090201010b0113010301050201040110050c000004ff020508020101030d0c030409050c0504f702010309053220200409040a0504eb02060701020101030109020a060103010b0101120504e90202030c0420030901030d033009030401100504e5020b01100904060103060304010c0504df020b00000306030104070c063f51082204030e000000040602010413064707472a020c01ae00097a0104f7020203030d2408042f1005050301020101100504eb02033509380b0e0102080504e9020c0701020119010c040403010c0504e50207000004f102090201040b012f01034607010c0504eb022a010216050503040c010a0504e90205000004ed020407010102051b01030108050c050271002d0101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block69 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨317,1,true⟩],463,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block68 (.nil))
      24 1621 0x7a5020003cf19de02b911fc8af8f30ae486c8c507d9e08f9f05fed8fdd103cc82989702c8cadab501c5939cd30199abb2dd6dc3c8e741dbdef11685eaa115f3f4fb15e29ccd46000501cf01acce8b07a0deef04fbf09d04b4aeed04ad9fa903938f97038e848b02fdc3ab02b9c4d902b5caa50290c2b12b000501af01bc8fcf0184d6d93edac50a000601ab0108fad3068c8f02fbe709000601ab014bfb259316a52707000501ab01cf01001301ab01a40103d302030000021406515807010606070a13000a01ac0103d319e202b9128ffab9e70aeffcd5f107e2a298e30685a8e8cd03cffef1fb02cbb688a101c6ed9ec7019ad4fba96ebcd88b42a4b4ed169e9add168c91cf3e000501a701b4de9f03000501a70196ccfb01d3fadf0185e9b53f9ff10e000701a60184c7068c8f02ff8b08000601a6014ccf259316a51d07000501a601d301001201a6010701000606f501140201081d04271206030106030e0e000c02b801eb020003df19ee02b912cbc8fcc30b93defdf507fbe8b5af069998a9c102d3f891e501cbfba4a371a885f743feb6e116e7ac9116d4e7cb370005018c01cd8edb030005018c01a186a7030007018c0140eff5030007018c01a2a3068c8f0388f7080006018c014ecb02000a018c01df010013018c01ea01000502b801d1020003e719f602b912f3a7feab0babcb98cd088cecc8b706a6b7ffb902d9ceedbd01cfafa88b739aa4bf458fe2d917988d891785a0f337000501ac01ddaf8303000501ac01a881ef03000701ac0141facd03000701ac01b68b068c8f038fbf08000601ac014ff302000a01ac01e701001301ac01d0010200001f09020103040301190b200307010b050a020101141a000b08c50106c5020003eb19fa02b9138797bf9f0bb7c1a5f90895aed1fb06ad87eab502dcba9ba901d189a9ff7493b3e345d8b8d517b0bdc5179dbdc7380005018c01e5bf97030005018c01abbfd3030007018c0142bff9030007018c01bfff068c8f0392e3080006018c0150c702000a018c01eb010013018c01c4010005018c01af020003f31a8202b913aef6c1870bcfadc0d108a6b2e58306baa7c0ad02e290f78101d4bdade77685d2ab46e9e4cd17e19ebd17cdf6ef370005018701f5dfbf030005018701b2bb9b03000701870143cad1030007018701d3e7068c8f0399ab08000601870151ef259316a51b070005018701f3010013018701ae0102000006a5020003f71a8602b913c2e681fb0bdba3cdfd06c0f7aba902e4fca4ed01d697afdb76fee1cf47b2bac917f9cef917e693c30ef3d0d707fdefd3400005018401b5f8ff0300080184018ffd020007018401dddb068c8f039ccf028485019c8352c310000a018401f7010013018401a401000503920103fd1a8c02b913e0cda3a90bed94e1ff06caef8be302e99da9cf01d8deb2c978b4b8c5489fbbc3189e97d3188abec12f00050187018a87f1030005018701bb95d503000701870144f7ff03000601870109ecc9068c8f03a1c5028485018b973bd311000901870103fd0200120187010695020005039101fb020004891a9802b9149c9be6850c90f78a8306dedeccd702f1dfb39301ddecb8a57b9fe6b149f9bdb718e7a98718d394bd320005018701a2b8ad04fbf09d03c5cf8101d3fadf7f96b946c8831ea3e91295bf0a8aa5068c8f03abb1028485018ebb3d872c000a01870189010013018701fa0102000005f70200048b1a9a02b914a693c6bf0c96f290d906e286c29502f3958a8901ded9b99f7bdcae834a9de8b518f3c1a518dfa2e7380005018401a6c0b704fdc0a103c7adf301d4c08b7f96b946ead91eaddd1295bf0a8f9f068c8f03ad83028485018f813da525932e00080183018b010013018301f6010005028b01049d1aac02b914ffc9aac90cccc5ccdf06ffede3c302fff898af01e6aec1e97ffdb2e54ce4eba319e19bb319cca3e12f0005018701cb89910593b8d703d783f50290c2b17f96b949a2df1fb3bb1295bf0abbe9068c8f03bbe50280e16fb93fb326852d00080188019d010013018801d30101000005c9020004a31ab202b9159db0cbf70cdeb6e0e10789e5c3fd0384999d9101e8f5c4d70181b389db4dd1ec9d1a85e48d19f0cedf0ef3d0d708d7a1af059ae0e903dca0cb0290c2b1019ee0994a8ae12ab2931295bf0acad7068c8f03c0db0284856fb9408d26bb16a51a07b707ab04a302bd02bb02b9693f2d23150f09070503011105c80102018b002d0101000100
      (by decide) ⟨231, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block70 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨317,1,true⟩],421,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block69 (.nil))
      19 1959 0x40202100a3011071842081202030e000a04df01098f0200040006019b0110abb88fb10500050196010780aaab9505000501910103a2a4e9bd05000a018c01018bb6f8bf05001001870113e5bd8f0400350183011e010018018301098e0104cb023182a8ae9303a519b402b909e6eebcb705b992dabb02aae3b98701b3a288d163cbe8ad3be0d89b1485edab13f5c88935000501ac01d7a4b903000c01ac017a97bf3982b706000701ac0192d1068c8f02d9ad0284850194814589259316a51915000501ac01a501001302aa01c70104000006041502491503182e020302131200090af00108c9020004000601970110dd8ef1d30a84d5dde50795cfc2ff0f000501880103ac9cc9f705000a018301018edeedfd0500417e010508c501067e011302e701c80104ad023297acd4f903af19be02b905c9daa5f102b1efebd501b7c38db365facec73d96af9114c2e6c114b28fdb2f000501af01ebcceb03001002f801afe502000701e901abb3068c8f02e1c70284850197c346db10000a02f801af01001302f801a40104000010020c050613100602020a06020513000b0390010601e60110e786d28d0a8ad0e4bb0799f0c7e10f000501d70103ae9af6e905000a01d201018fb3d2a305001001cd0114add8b304000801c90106e4c8910400050392018fe693048991d7070005039601f8ffe902f49ef502a59ca702a1c2db0f0009039201aff7b101addb9d7f96b97dd5a37c8aa75aebbb4bb3954ab9b13ad2bb39f3df1f001b018f012e010006018f011303a101bb0102040401010a330103030706300804020201120532b593f6a703b119c002b905cd829baf02b3a5c2cb01b8b08ead66b796993dbada8f14cefedf14be9e3f000601c901efd4f5030005039f01fdc3ab030005039f0196b93ad2bb050007039f01b0ad068c8f02e39902848501989d478510000a039f01b1010013039f019d010300001104060301010103062302050204060a02011218000514010b060301030204140f02051007040e0f000c0389010601f3011184edf3bb0a9cc1f8bd07a6d3d6870f000501e40103b495fdbf05000a01df010191b1ff9505001001da0114d1e68504000801d60106f0ccd704000505b401978ea50490ae8102fe9cbf0b000507e101f9b39302a9a4b102a5c49d0290c2b10f000502e501b2afb701b08fab7fb4957f96b97de6b15aebbb4cb8f34bbdb73bbabd3adab936c0bd2abc872ab29329f7bb1ea3e919bdd1310018018d0133010006018d011302bd0197010204020201011123080e032f050c02031005338ec9dab103b719c602b905d6f9fbe902b7c6c7ad01baf7919b67eced8f3ea7db8914f3c7b914e2c9830ef3d0d706fbed9304fbf09d02fe9cbf01d3fadf7fb4953bbabd58000701b001bf9b068c8f02e88f08000501b001ab488303000a02af01b701001302af018b01030000010314012a6c246c11010405020403011016000c08f901060198011198ddb4af0aa8b885e907af95dfcb0f000501890103b892d7a305000a0184010192dbc7e10500427f010507b401187f0108810104890233ca989d8d03bb19ca02b905ddc9e6e502bab1f59901bcd1938f68e5fcb33ef0b185158bf7f514fae5d730000501b00183fda703000502be0181daa303000501c40180c8e13bffe906000701c401c98f068c8f02ebb3028485019a8748d7259316a51815000501c401bb01001201c40104800103000002050214031405020202100101010e15000a0589010601b00111b6c4d5dd0abaa999eb07bbf8edf105e7c1c79f03be8dddf919000a0197010194d9f4d3050010019201158dfce3040008018e010784d4a104000502a901a3a6c3049cb2c70386f6f90381ffc502fdc3ab1300267a01230100067a011302b101e30103f30234a3ce819703c119d002b902bed2f9fb01bf9895fd6a9bd3a93fddb1ff15b0c0cf159f90d52a0005019b019095c503000502b90186f6f903000501b70182a7d33ce7eb06000701b701d7fd068c8f02f0a908000601b70149d5259316a51707000501b701c101001302b901f10103000007bf020009000601c50111dea3d7c50ad295b4c307ccfd80f905f4e19d9703c68791c102c4a9d5d31e000501a7010197ad85eb05001001a20115be8efb040008019e010794daa904fbf09d04ad86db04a682ff038df2c10388efed02fdc3ab02b5bccf02b1c8e3240026018201250100060182011302c001be01000502c401330614023103050103050e05359aeb86cf03c919d802b901c2cc99e56c8df1f140eeddf715e1a1c715cfc9fd2c000501be01a0b5ed03000501be018df2c103000601be01d0eb3df2c305000701be01ebe5068c8f02f6f108000601be014afd259316a51607000501be01c901001201be0103df010400000e09040213021b01030312010c0000000101020e0a3f0306121e1b03120612011027000a01c30103cd19dc02b911f29398b90ade8bc1ef07d5bf8abd05fbb1889303ca83eba502c79583bf01c4a69bd90198d6ceb76d87819541b7b3f315f9d28315e7e6d10ef3d0d707a8c68104fbf09d0391b0a501d3fadf01848dab3eb7ef1ea3e91295bf08f5d9068c8f02fa95028485019c834bd1259316a51d07b707ab03cd02bd02bb02b9693f2d23150f09070503011107ad0103df0201020406011033092f050b060c0503d3020101010401010213301023080d030102010212050501b9001d0101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block71 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨317,1,true⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block70 (.nil))
      15 1271 0x51401010302160806160608000714012006020202021a0f0302020212070e0f000e089a011001ab0106bc99def505000501a6010382bf9b9d05000a01a1010180eab3df050010019c0112a4f4af0ef3d0d70800080194010502c601da958f03d497a307000502c601d2d89d030025018401220100180184010be50105f5022da5b498b30385199402b90f8cbc88910987bdd1d705849482db029488caa701a5d1f9b15c82ee8d379ba8bb12c2e9cb12b3e2e90696a399068ca6e503da958f0287b6b37f96b943deb925d0f51295bf07c3b1068c8f02bf8d0284850188e13fe967000a02de018501001302de01f2010300001e132b01041e1127091902020e070e14000a02e001f9020003001001c30106cd9df1fd05000501be01038ab8cee505000a01b9010183bdc4f705001001b40112d586c70ef3d0d708000801ac010502e001e3f5a703dde7db07000502e001d9d3e502d5a5c107000502e0018cebeb0289b9cf07000502e001a1a78d019fa2c9070021018401280100060184011302e601f80105bd022e9cd19deb038d199c02b90fb49b89f9099fa9ecaf0591b3d8d30299dfa5ff01a985fd995df58cd538acd4b312f3cac312e49c9106a6c3c1069caced03e3f5a745000802e10190e126b3fd1295bf07d799068c8f02c5d5028485018bc94191259316a51d000607e4018d01001302e101bc010400000f080141041b2e06160a0402030113000c02f3010ac9020004000601c9010fc88acaed05000501c40106d5dffbc105000501bf01038eb5a8c905000a01ba010184e78dc305001001b50112ed8fd30ef3d0d708000801ad0105059d01e8e5b303e2cff7070005059d01dd91c902d8ddd50290c2b1028fc6c7028c8ffb01d3fadf01a2f79101a0effd7f96b974b0c372f4c728001e7f012a0100187f010ac80105a5022ed89fe0c7039119a002b909ab9ff9db059883c3cf029ccad3eb01aadfff8d5eee9bf938f5aaaf138bfaff12fcb8e506aed3d506a4aff103e8e5b30290c2b17f96b945e9f526e5c11295bf07e18d068c8f02c8f9028485018cfd41e5259316a566000602c2019101001201c30105a4010400000808040103310d04020402010c1300051601650402011b16120203120601050402011011000e04de01060197010fefe9ccd505000501920106e6e48ec9050005018d010396aedc9105000a0188010187ba9edb050010018301139da1eb0400317f011d0100067f011302bd01f5010581022fcfbce5ff039919a802b909c38c94b305a5a399c702a2a1afc301ae9482f560e0bac13a86d6a713bcdbf713acf28d06bef3fd06b4b5f903f2c5cb0291bcd37f96b9479c9d2788d51295bf07f4f5068c8f02cfc1028485018fe5438d259316af1866000501be019901001302c101fa010300001839110836260a0204070a10000902b401099f020004000601ab0110a1c0aef705000501a60106fc89a6b305000501a10103a0a6bccb05000a019c01018ae294990500140197010ef3d0d704000801930104fbf09d03fedde903f8a4f502fdc3ab02ece7cb14002501830122010018018301099e0104d10230e4c18ce503a319b202b909e0f3b5e105b5eae4fd02a9ade29101b2b587d7638fa0db3bbcad9d13f9d58d13e9b9df13d9b8c906d39caf06c8bdc302fdc3ab01d3fadf79cd9938dfe11ea3e91295bf088dd7068c8f02d7db0284850193a744df259316f51907b707ab03a302bd02bb02b9693f2d23150f09070503011104cf0104018700150101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block72 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨317,1,true⟩],351,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block71 (.nil))
      22 1875 0x360205481f020315050670180c010e0f000703a70113ef0202010313024611020643091204030e0513eb0204190413020102020a02010301030102100513e302050e0301010345070c02073130010e0513d9020f0719090f01020404030201030101020101120513c754000706c5010701000e01b60105efc7899105000501b10102dedcf39905000a01ac0174f4a6b304001001a80110cca2c30ef3d0d708000801a0010503ba01aea4a303a8eda707000503ba01b3ac9902afbbe507000503ba01ef85f701ec83eb0700210184012501001801840113bd0109e102298cf1bff702e118f002b90dd9d0bffd089c96d9cb04c8c5bfff01fac2addb0196a7e89d53c0e4c9328da2df10e7b5af10d9e0f505cd91e505c48bc103aea4a301ef85f77f96b93dbc85229391149dcb06ea9d06e4db02a1c95f000602ba0155cb29af04000803be01e101001202ba0109de010300002309141f0805030c0906010101030103100000001a00056901dd0205230501010301020101040406050204100511db0202050e0402024507162a24130c0511cb020116044501020e020304014807050a03100511c30234012f012c022902062605070c0511bf0204011303024401010707600107020201100511bd020b0000000011b702006c001001ba0105fcaa97b705000501b50102e4d7f9ef05000a01b00176f2d3a504001001ac0110f0b0950ef3d0d708000801a40105038c01b5ccb503b089d1070005038c01b8c8ef02b4d083070005038c01f38e8101f085ad01d3fadf0b00210184012601001801840111b60108dd0229e6a7a48102e718f602b90df7b7e1ab08ae87edcd04d2bda0b901fee3b2bd0198eeeb8b54f6bbbf32faa3d9118bfe8910fe8bf305d9aa8305d0908703b5ccb501f38e817f96b93ec1e322ddb714c9cd06f98b06f3bd02a6bf5f000802a2012a8902000803a601e701001202a20108db010400000fcb022f01290402270a270502191a0c050fc9021f02022701030101010506060403030110050fc302051902490311034e0e0204010c050fbb020f0a160e0402020101020d0407010e050fb50209540005039b011001d401068daeaabf05000601cf01ecd1adb704000a01ca0179c5e4bd04001001c60111a0c2ad0ef3d0d708000801be0105039b01bfaccd03b9da89070005039b01bfc4b702bbc0ab070005039b01f8c3b901f5b28501d3fadf01958eef01939e837f96b96ac1bd6995b95aebbb3ff48b3f8cef36c0bd31daa52b001b0184012e0100180184010fad0107d7022addc4a9b902ef18fe02b90e9f96e39308c5f488a504dfdcf6b10284ba8e95019ca2eef356e8da87348bcfd111bcdf8111aec59b05e9caab05e0968f03bfaccd01f8c3b97f96b93ff48b23c0bf1295bf078cf3068c8f02ad875f000901f5018101000802f901ef01001302f901d6010300000ea902250743020101011834020c1f0c050ea7020406031c0005039801181002010201010102060604040316050e9f022a340f05041430021501100206010e050e9325000702fd011001b201069a91b8e505000601ad01f2ccb48d04000a01a8017bc491af04001001a40111c4cfff0ef3d0d7080008019c0104fbf09d03c6d4df03c0f6b302fdc3ab02c4e18d02c0d4c90290c2b11c0025018401240100180184010e9101078b022bb6fa8dc302f5198402b90ebcfe84c108d7e59ca704e9d4d6eb0288db92f7019ee9f1e1589eb0fd34f8d0cb11e1a7db11d2f09905f5e2c905ec9ad503c6d4df01fccbc37f96b940f9e9248ae51295bf079be1068c8f02b1fd5f000801d9012bdb02000802dd01f501001201d9010788010300000da50201410204150424240c0704020c050da3021a080101170114030102060204020402020112050da1020f060301010202181002023c000702b0010603060216050d9d02070a000502ad011001920106a6f4c78b050006018d01f8c7bae304000a0188017dc2bea10400410184011c0100180184010d910106d5022c90aff1cd02fb198a02b90edae5a5ef08e9d6b0a904f3ccb7a5028cfc97d901a1b0f4cf59d487f335e5d1c51285f0b511f79b970681fae705f89f9b03cdfcf10280d3cd7f96b941ffc724d58b1295bf07aacf068c8f02b6f35f0009029501b5010008039901fb010013039901c8010300002006040202012b0c00050101010100052c01010406011605000514011a0602431d2a0a140d010402020d00072801050f0648051531200402020404010e00061401010d0505050e460218480c0208030e0f000516010302144a010118181c140c02040402011011001302ae010cc70200040010019a0106afb6d0cf050006019501fcc494c704000a0190017eec86ed040010018c011280e6dd0ef3d0d70800310184011e0100180184010cc60106a9022ccbfeb4a902ff198e02b90eeed4e6e308f5ccbdd504fa9ca2a1028fe7c5c501a38af6c35acd979736aea7c1129ea0f1128fb7eb068a8afb0680a29f03d2ecfd0283aea97f96b942d8db2586cf1295bf07b4c3068c8f02ba97028485019c8356d72cf116a51907b707ab02ff02bd02bb02b9693f2d23150f09070503011106a30104018800190101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block73 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨317,2,false⟩],541,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      27 382 0x5d902050101560e14461701030a0505d711000901b501cf0201000014106303021e037302140c0101010e000000030707018079160704060c0c0224000502ba010a5701bd0100055701b502070254071d241a1909010a0505b3020300000604040503040504010108020e07030101120c040101121002011a000000270f040201040103021f020102011a0702150d041447000a6301ab0100052b01a9020d0502010201010e0801010c08010101010d07010202160505a502031e00074201a102010000050501245d0a02036a180707060c03090502120000003204070203010201010114040b2401230101122e0009018e010593020104000740018b02184c03030138230110090a05020000058502052c07111b1b015704060a05058302021b04360d010418243001030401030110050581020500000106008105830239080301010114050c0506050c090e0505810203000004fb0202071503301803154107041001020101100502000004f50201000004f102017a00330101000100
      (by decide) ⟨270, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block74 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨317,2,false⟩],467,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block73 (.nil))
      19 389 0x1060081079d020d030107540a162436070a050797020300002914020202041f030314020e031b020510000000020801244d1c03031b06482202050115093e00091a01550803010206021a040106041b04011e06011213000a01af01f10205050303010103020101130102010f060201040c0703160506ed020300000d0804020801150e0118100e0309062f0007600101060081000006d90211010101061817030a04010601010e0506d50203000006cb021103031405180c01040304010c0506c7020300000e0c0201081709021b0a010213020c0210000000271204010901061e1b09120606050159000901830108100a011c020106061e22030c0d000a4f01b5020100002c0157060c03150c03482402100c04031500094f01ab020d1f5937130f0e01080506a9020300005a030106020301011d081b09040e0406060101011400002900081e019b0201000060010601010201190a0124180208020110160007200106810201000005fb0210045d031020330114010a0505f902031900230101000100
      (by decide) ⟨233, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block75 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨317,2,false⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block74 (.nil))
      17 455 0x2a07070102020303021b0b05020c141210011213000a6901c7020335022904260d44100206050c0508c50205050304011a10060202100204010e0508c3020a0102050102010101140301010e170c100508bf02070000050e721a0a553008120a06014a00061201130201030203060a29240d030c00000f000a4a01a3022108021306040a1b09030a05089b020f0304010102020c1604021008050e050899020500004e0c02040604010105011c010112060604010102130e0101184000093c01088d020c0317470202154d10070a05088902050b0d2b0103090206050a05088702050000140902052467050c1101010302010e33000a6b01ed020e03050201010c0802010d080201030b04050201140507e5020300000101060215050d0c1605170b0c000000290f080821031a030501011908040e3d0007240101060081000007c70201000009244d1c0102224a04140b011705081b000c5501b5021b04020111060316040d010602010e0507b3020505120501461634100b0a0c0c050400000213040403061b0102141003020d0c07100000000616010623051b060114040701010501104b00091e0107ad020a08170330181202420a03160c0507a9020315001b0101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block76 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨317,2,false⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block75 (.nil))
      13 382 0x50403010216060867041a0902482304211100075e012a010503031e06140b090e080a010e000011000c6001db021202050f091604020208060101030e050ad70217013008100e0949051102010c050ad1020500000c0704246007020224471711100302090401123c00066f010b01020301281a02060403090c040202031212000b01a7010a85020d1a450201184003030214050c050a830208030213074403010f01341e020a0605100509ff020e5f030d51060f0303010a0509fd02070000071a023e050503020e0211020c48000a5601ad020404040218040a0a020a020802010e0509a9021506011c0c010102040d010b0c0509a3020500002201015509020c021a066e1608040201103a00051001280164200c4e0f2908030a0b000b6201099d020608020101061606120f010203060e050993020300000301041b660a216a0603130f0c260007310108d50208030217481506340d05020216010e0508cf02090502010304021a1413010202010e0508c902052a00130101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block77 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨317,2,false⟩],355,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block76 (.nil))
      22 1272 0x1293020e0c0504170e1b01010c00050784010e02020305020107000501ea011a051287020805070504210420030101020c040701060512051285021e01035a0f02035a17061c1f02010e0511f90201031a01086b1c0105014a26040e010506400005079e0111f502000501e9011205060302670102011358190d25120511ef02080708040405170f190601020103060a01010804040116050c000022031b1b0804010202010b070701050401011241000905900111e9020605010f08430716025a02050c0511e1020d0a01024a0d093030010a0511dd0201012b062a020202011a0d07022f0131100511db0211074104020116261d04020d01090201100511cb02082801015100054601050398010601000505800101030301180511c30209020602041b0b0303011300072e0102030301010301030201011c0511bf0f000604a3011107060104000702d701052a010301000820010101200511bd020f00000ff302020e0005058b01161b0507010406000501dc010202040a020e0101011a050fed021a3c0304050607100202040406010e050feb020b1b660404050101020315020601930e050fe10205110a3c090202020104040a01010901060112050fdb0209000000000fd5020e09013e0a0b016309010a050fd30233080a01070106020a0202020201030110050fcf020d050302061201010902010502018500055a010213030116050fcd026a020d2d1e0203010e0604010c050fc9020402010e083b080501030c0a4c12020110050fc3020502021802040806010101050208050610050fbb0203050302021a0802050102010101030f03010101010116050fb5020f00000ecb020724024f14010a05150a7e020406060110050ec5021b0a061f160603010202060a03010802020512050eb70205000000000eb30209020104010201020202130e0803010101030401ac0006028701071a050ea7020703183e020103046c01010802010e050e9f020910050141010f030606480c0a030e050e93020700000dc302010c0902245c030c10156b160904020110050dbb02080c022705014c160a1c0846261e060110050db902011c085d05040303190b4a221205076b0005028801060000180b011b06090a0c0106010314010f01101400096b010dad0222410910040248040c090a050da302100201020104010101010402070206020706010205010204010103040808020120050da1021a08010f090a0804030d07050c050d9d020700003e020301020103130f120c0102010a0c08020101020316620009019e010ce10203072108010602020b00063d01040310050cdb02055e30252809020b08050cd5020101183b08060115032c1309030b0402040112050cd3021c1802070105020103020108020202020204020114050ccd0213051106020307080301030204040202040712050cc90202021203013f02020401131d30110104020112050cc7020d0000130b071e63061c0b3636021011020e0184000a01a101fd020218060245031830180f010402030e050bfb020802010205010101030202160204050503030204100716050bf302050f0701014106013c0e180a0207010310050be702070000070b0a050201170a051e0402030f02060a01125b00051c010a09010605010703241706050202100206020402020116170005160105160503251b02010404060c060901011011000509010106008104000a1f010b8d02064e0f0202184e070a0101010c050b81020315001d0101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block78 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨317,1,true⟩],541,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      27 391 0x5d9020b030301020102011701010a0903011401030101140505d71b000901a801cf020100001b030c010202350d0504041806010e0000000f0506030201012301151213060108020101122a000a5101bd0100055101b502070d5e0212360a0a0a0a08010c0505b30203000006040501040501020304011232020101011801090201160000001006030302022002030f0e0c0c010c071041000a5701ab0201000005a90222070101010102050e021c090f010e0505a502031c00073e01a1020100001101020105010202010401061707012201071d021400000004404113032721433a0d03040c2a0009019c010593020104000750018b021201010104020102011504130301040607030501140502000005850204030301114b08100443050c0c010e0505830206020301010c0a02410403480b0d04050f011205058102050000010600810583020d0204031b0c0c010408040305010e0505810203000004fb0206025e0a15281d031101020202010e0502000004f50201000004f10201018800330101000100
      (by decide) ⟨270, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block79 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨317,1,true⟩],465,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block78 (.nil))
      20 389 0x1060081079d020c07020301010202010d0c160b010a0301011205079702030000216d1553210902040c130a2c000801b601f30214020202010c0b0215020c0805010e0506f102040f020d0a190309030602050c0506ed02050000050a0202060a111102010f15110c0602103a00065e01060081000006d90215040104020b0a17060f04040c0506d50203000006cd02020116023b0b0202163013050a0a0203100506c7020300002d570c08010b55101d06190204440005019101020b020108231a03220901010c0d00071601011509051f4824200466060510100e000b6b01b5020100000b0306060301011904020401011803030401030d020b020501011a0000000c0b22087d020f3f54010a2e000a3301ab020d010104040101190b0c01040c020601100506a9020300000c07010501040e0e07250e0d07030e00002b000820019b02010000060804070206010212072f1801030205010112180007240106810201000005fd0234070b021c0f04010301080b01010e0505f902031d00250101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block80 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨317,1,true⟩],433,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block79 (.nil))
      17 497 0x5106040601032f160a020c020d080e0f000a7b01c7020603040102080f0104180a0206041000051501c50213020401020202180d06040312021000051501c3023a0201030101020201190d090b0d0201100508bf0207000006020102190a6d1d063d121e02170b2900076801050d07010401030205013a060206090d0204020114000017000a4c01a30212030301030201011106011202030109040603031405089b0207021d3c05071834130102260005710108990205000006090b020305040b1401200402190915000b019a01088d020a0102163d254a08020606010c050889020b1a34141602301308070e010c050887020500002930082c03060803070408010c35000a5e01ed021303020101040d0301021b0707090e0507e5020300000e052202026703020185020903011a05021000000012070103020113181b1d0d010c3a0007180163010601010e030c290205130602040110000013000a1e01c7020100001b030d02032917060210080604030e14000a5d01b7020d03020e0804180202070b030c0507b302400103010101010208070205161802011005040000130101051807480f0c0922025916031203030601140000004d090b01060114010e250101010e01090c0112530009220107ad02010701021301044a1232081711020201100507a902031900190101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block81 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨317,1,true⟩],399,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block80 (.nil))
      13 408 0x6402061906710707020c07020c00067b010e060605010a2301040d0f1606020404020112000015000c6101db02070404030104010c0d120301040e0402020112050ad7020a04020202020d090119020603010c0310050ad1020500000602750f151b094d170802090b0d0101104200067801060501887206150d160604030c0d000b01bf010a87021401020214041307090901040c050a83020e0103010201030105010b0d0c050402010208080502160509ff020b06010412120b02010315010c0509fd020700001b050103021d1712020204080a02020701011256000a6001ad0208030304020119020a0e02080e010e0509a9021e0407060113100d0901060701010e0509a3020500001a0a010203020101010111121a0e16040701123e000516014d1502030101031d06010416180e06031011000b6401099d02010616010148120641030a03010a040110050993020300000901050401050117012805020b0e0205102c00072d0108d5023411030c0c0a0e030f020d00051101cf0201471b28120a0403060b04010c0508c902051400130101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block82 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨317,1,true⟩],355,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block81 (.nil))
      22 1198 0x1293021406340e050104020101050c0f080e05128715000506d40105041505060401011809000607f4010504a1010f0502000504d9010120051285025e0e240f0404020404060b06050105030201120511f90206010105018002070119780d0413010e0511f5020d0d0f2f0202060501020102020b0340000507c8010101160511ef020b0000000011eb020002e718f602b902f5e783edf301cfd5d7bd877ccd81a4d129e6a7a48129c4ab8c9b0df7b7e1ab0de0f7a18f08ae87edcd059ab2a9e902e4d7f9ef0198eeeb8b67d4d0bb32faa3d9118bfe8910fe8bf305d9aa8305d0908703b5ccb501f38e817f96b93ec1e322ddb714c9cd06f98b06f3bd02a6bf028485019c8356d72a8916a51f07b707ab02e702bd02bb02b9693f2d23150f09070503011111ea010200000ff3021706024303012b1d3414610e16020602020112050fed020f0a060104061608140601d30005018001020606160114050feb020602020402022c0104010203010204010101011e0202020118050fe1021101020206081402560d0702224c1b071e02040114050fdb0209000000000fd502340a4a000501e2010a0606020202030e050fd3020c050402021712000502ca010503090604030112050fcf02370a03010102180e020202020103081b00050101020316050fcd020f0a4305020244130b080412000504d5010fc9020a0a044305184803080108050c050fc30218010301010e0b0309031e0008049001060914050fbb020311053d04041506281c030c09050e050fb5020f00000ecd020519096b036c1b21020802010c050ecb020513010535000503cf011c020e060c04040101020e0405010b18050ec5023f05120d27060204070d0a010c050eb70207000000000eb30201032f00050d010202020a0806060401020103010305160118050ea702110401011108040603040103010b0f0110050e9f02040102021402370a06011301301c180110050e93020700000dc30202060407041e5903111211018806050e050dbb0204244d1c050c5818100211140c050db90205000000000daf0201240403010203010604040404030e050dad020e01870005028d0104060117050204010204040504040804020118050da30207080c3a09030119400803160c050da1020b0115053a070202034821070401030110050d9d020900000b18076b07021c2442060d1103040e4f00090196010ce1020f040501012204040401030404060204020112050cdb020a020213013811020104500f13030e050cd5020c4f020201182813160b02030c050cd3023e0305190102120a040c02010c050ccd0201040952170331131a040a050cc9020c0204071a0404020101036900064c01090108020316050cc7020d0000080348280b0d06023c0c3f0926200201101e000a019d01fd0204020b490504021801280c141403010110050bfb020402010301010101020101020201010a070707040204050202171a050bf30204083f0402054a180404060404010e050be702070000150209060b121d0b021906010c5900063e010b12125809060966250102041402060f000818011c021c0206570a0b2424480206060c0802011213000509010106008104000a1f010b8d02070408031b13010d030408010c050b81020315001d0101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block83 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨317,2,false⟩],511,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      31 488 0x687020c05031f040301870108701e030c050685020c03270201510714021c06018e01020e050681020500001701120a020101180d010c3901031103010c0a06010216000000110f02141407010101a42f0a01b61b01060110590009038b0106810200056201df026a01011207082502180103070e000501f601dd0100052501d302060d0701010204010101100908020119020602010e0b030503021a0505cf200005018f01c302100103011c08560c05030501203c1c14180802010101161900051e01b90201000005b102110301244c1f010317044a2107190b01100502000005ad020d0205041506051b0903010c040403080101120505ab3600050193019106020207250c0302270c08010f180504011213000701d10105a502060d080702011a0407100c15020d0702100505a11700054201970234010807041b181104030d0c08010e05059502020b070146036f691825010204050e0504000005910203010101013d08070913010201010e05058d020300000589021d0204021014111102030d0d040202011005058758000825010587020902070121046107082046140708030d0b070103010116050583020300000106008104ff0201000004f90208020601010101251906040103010b1001030101140504f70203000004f502014e003b0101000100
      (by decide) ⟨255, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block84 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨317,2,false⟩],451,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block83 (.nil))
      21 520 0x712c011b1f019702050701200603030403101200086201d10205141548242202661301080f0c0507cb02131b04066602020321590c0d0a0112010301120504000007bf020b011e07480f0a0407246c04090c02080101120507b94300050186010f10040605063137240301080204011010000a4f01b702050d080801011d0602041f0319050203100507b302130701020401020101021d030119010702010f0d040301021805040000230a051501c10216019c1a06062e02070e45000901b10107a7021302080901010e0f03220501031203060601120507a10203000006f902010e020201014305483d034608240423100506f702240204581302020e5c260e1101030e0506f302050000062d7725030e2e01aa0322030608010e5b00084f01df020b0b190107017e143c30030d080602020201120506db021904020101010101041b22090b0b03050104120506d90205000029082e0801970a01307c230e23020606011000004700082001d30201000015040c060406011617052916011e04080403121800077e0106bd021521046a0224520f1a0f02050c0506bb02100d0802010102041e060f0213010d110601120506b702060b0a050101010304170523080a01100403120506000006b1024c0c0c01020202100b2d01030a0c060102010101140502000006a30233010108020601201f0b0409020e07011005069d02037700270101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block85 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨317,2,false⟩],411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block84 (.nil))
      17 535 0x13020c030b012810019d010301061f0f0196102e06011417000516011701d709340202019101060a18120c0110000503c7010a3401bb020607040e1004020289090206070c0509b102030000151602010401033a1215020504140f09090229000a660109ab0212080c0202020301240f0e05060c09090201120509a9020e0b0502032001040b030b0e011e0201100509a3020a01020201020202021d011d0d0d010f05011205099d02070000110f0908350101943d055c4a022001030206075c000b4c01e1020b191f01652308442404021010030e0508dd0203230657161d0204016f0a0e03042300057e01d502050000020c0d03013501a32f06019a0902121103030b01121a000a01ab01d3021b0101082a041017020c060404070e0508cf020d022b010148190b1d680b020b010b0c100508c90205000008af0206080e0305320c02060101040b0c01020601120508ad02057007120b21016e0d0d020104010201100508a70214012101016a24491b04090b0b0101060203120508a50207000007130c0103010506310526080b1212090701120189000516010b011f010c012701102a0a030411160c1011000b6d0108970205037d0e0722700b0d02040202010e05088f020300001d0401c90602066c4c0116561c02030e290009390107f7022d63020207160304077b030605030401100507f502120c050101011b0406011e0a090d05010302120507f102053000190101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block86 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨317,2,false⟩],385,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block85 (.nil))
      14 548 0x260a120201010202033b1e04040a040c101312000603ab0117120e0b020211220401080c2101021608020a0204030101180006018d012a061414070198111620019c2e0608010e11001103f3010c9502020f1202016302060f05106d021c0202020112050c91020505080808271c020202040808070106040112050c8d021202021c03056308010f0e06012455010213010114050c8702070000790705010902010209053a1002100a040202120c0406020b1866000516011f0506023505019f0201a732142001020e11000517010182160a10261525020c021a02020202011012000f02cf010ba10201040f1104610a011e42270d20010e050b9f022105501309020d395608080401020e050b99020f04031b050301191107010a0205050110050b95020b0914481b04051f056c020b11070e050b9302040f760109011058061a08041f020e050b8f020b00000a0c1008040401160f4501041203120e1078000a6401ef02030101030332120205030808040410000501a601e5021803010402280214030503071408040110050add020500000a396c24070b36701101021201021c1f0401122d0005160102020c0808061b040e042c08020203321011000b66010a9702080a02060201142a08030402080a0901020112050a95022a1a010a24190202014a0424018502060410050a9102040123037b100546280b010f0102020310050a8b020f10030201020c0d05250102021c040310050a8902095b00110101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block87 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,2,false⟩,⟨317,2,false⟩],319,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block86 (.nil))
      27 2117 0x28b5020002cb18da02b90b8eca99d2cffd06d5c68fb1c9cb03da98ddf0efff029cc28590c3995fb8f585c5c95eebacb096b31fe8a781ecc31fb4f5d580c7138bb1818df50acdb7d5f9c14a000701e901dd878094a301c1f5d5b5f774ad8086e1278486fc9126e4aad7cb0d81acfedb0cecab9aff07e79aff9d04ab8effc92e000601e9018edfa4bb4fa6dbaf2fcab6e90fee92a30fe1aae505a0b8f70597faeb0393bbe101e092fd0180e6bd39d1d72082db139b9d06b3df06aec9028fc302848501a2f574af36a726e516812b49000501e501cb01001201e5012801000505aa010002d118e002b90ba8aef6f5e28706e582c7ad87d103e2e4fcfccbad02a1d697e4ad9b6196af9eb2ab60c7b2cc8f8920b28fdfbbb91ffde795ca8513b7d69fd6ef0ae6859fe99347000701e101e3b0f29ed901c5b7cdd89576bafbb4f327decf838327bea991d10d9fc581810d8a92bcad07f9a9b3e704b59780ab2e000601e10191aabea150dedbbd30b8ea8b1092f8d91085f3bf05acd19505a3ffb1039ae3f301e49b877f96b93ad7b520cd8112b39b06c2cd0691890294b90280e176bd37a527bf16a52a45000501e201d101001201e2011fd10101000017c3020002db18ea02b906fee7a4d099db03f18edbbae3cf02aaa2b6f088c96487baf2bcf963b692a5adc321ad93d0e9d320f7a4abef971481befda5e50b8f86c5cdf149000701e201edf6db85b301cba5c0e6c779fcf3d79128f5c78ec128d4a6c7db0dd1ed84eb0dbbe99ecf0897c1b68d04c5f9d6f92e000601e20195d2becb5391b0ff31f0ea9910d0a3b310c2ecd505c0f9c705b886fb03a6fc9101eafded24000501e201b6a721c8eb12b39b06dbaf069189029cd302848579ff38f728d51a000801e301db01001201e30117c20102000016b5020002dd18ec02b90783fbb7a483dd03f3fdbb94828902abfebd8c819f64d1a3d08bef63ffbf8480b521c5e19ad9a5218fca96dd811490a0dce8e30b97a0b3c8b7068295e1e6ad02f084d6b3c501ccbbbe9cd17ad6f291972993df90e728f2a685dd0ddbf585cd0dc5e0ff89089dc69cfb04c9a781ef02bafacb950196c0f1ed53cedbd93295d0cf10dcc5c510cf84f305c581d105bc88bd03a9b49701ecab9b0180e6bd3ce2f121e1cd14a0fb06e0a906daef029ea5028485019c8355cb28f316a52907b707ab02dd02bd02bb02b9693f2d23150f09070503011116b40102000014c1020f770703010e0c0a4725040e0e01f9000505ff0114bd02151a03066505010101071109023d3025100514b90207110801070201650502021606050167051d0503140514b10212021907010201021703033c000606a101150101140514a1027a0a0518040402020502030608040403020302021405149f02090418090164051d083e3019050202031005149302080d1d030261040909040703040105018f020112050e000012cb025c08020197030706111b715a0903040201100512c9020e02151206060401831f250d02027032221401120512c3023916370c070403010209021f010601020102120512b5022a0a040432190804019e000506c501020201031606060601020403021a0512af020703161e01930f2d01b10c031b090c0512ab020101032202050b019110170f060b702909280f120512a5027918420512110804040104110c05020505040102140512a3020f00000000129f0201050a0b04030202580f030219040701911005129d0208190b04670e0c0704030501940c051287021f071c050511060206020101010303080304010304019b0005038b011a051285020c060a036d2301551902170902010e0511f902080806031a020406110804010202010304070103042d000502e0011a0511f502171b1709130503050102100d04030103100511ef020d0000109d0207011f022748080301020c061002100110051095020f0803010b010109010402142101150c01020106024a000503010101022a040204012205108f02091d170701940b03010530701351020401100510850207000000000fff0209021a045c0b0105020102071574230210050ff702090206020807141d060201070103010303020d09070616050fed020f100662030104020e14024414171b0710050feb020c08270c0408080101020c0802060202020112050fe1020107010417016f05020e0c52181e120110050fdb020b00000eef021b1e0119130b011418090126070a0e050eed020b0301ba021e0302220e01a41a1208030e050ee1022e3009018b0c0b2705086808310201250b0601120506000000000ed70245072608080805010a0806020602020110050ed5020602022501090808050102020102040c04040402020316050ed102050301265603080701031e0204481f05061802a900051901cf0204021a0802610202010402020c10024c241e060114050ecb025e070104042209050305030104010201010106080408060518050ec502510701080404031f070c0b0407020202080604020402020318050eb7020d00000de1021a06024e1c5d06064f1208557d08060110050ddf020c09081601a1021c03019016260b012c090210050dd9020902300601821e01335e27140607032306080312050dd302210c05280e01990204022b01ad0a0a22010110050dcd0209000000000dcb020f06040405010122140807030202020802020804060116050dc502031202234f1c032346280d180c050dbb021d04052f070107010502020204020701020f030314050db9020700001b1d022b0d041605070504040101070d0f0a0202020516029d000514010606060301a9240f3301bb0c0e050c0f000516013e180193040f020228080183182b0c070e11000f3d010cfd020c052864070115074c13152003020e050cf90204051b016b0207022444061a081a0603010112050ce502052e00270101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block88 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,true⟩,⟨317,1,false⟩],319,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block72 (.cons fangRankSevenAnchor315component_10Block77 (.nil)))
      14 2847 0x701eb010be0b1ebd7b0970786d18db4b6c103f5bba3f2badd02acf0af91bceb64f7be82fffb64a5bab0bef921d2bfabd5a9219c93dee6b51497f2e6ffff0b9bbfe3f1e306aebb80afa702f190b3a4c901cd898ea2c57b85bbe1c32981e9a0c15c00050dba01620dbf012b01001801ab012897010104000c0c9401c5e180a1e502dd878094a301c1f5d5b5f774ad8086e1278486fc9126e4aad7cb0d81acfedb2500060d9901e79aff9d04ab8effc909000603ac018edfa4bb4fa6dbaf2fcab6e90fee92a30fe1aae514000c0ed601050dc70180e6bd03000f0dca012b0c94010503a8011fbb0200080ffc010c97b69acfadef07a7d3dce2e8a90487e7b3c58fa502b7f19ef6a2e368d08e86faf367fb8aa7b6a122f084d7d3d122b7dad0f2bd14f6b681b2970bd081c7f19b06bd9cdff2a502fed0edf4f101d4c9aeebcd7fc5cfa6fb2ac1efe2a95c00050e8d010f0e920105a2f4b3ad02d38de6cd0a00250e92010180e6bd0400070e9101b39b06f7a105001101bf012a01001801bf011fba01020000180f140c03160a010101021b040301021017000701010a0cd201d0a6e988bf02e3b0f29ed901c5b7cdd89576bafbb4f327decf838327bea991d10d9fc581812500060dd601f9a9b3e704b59780ab09000602c90191aabea150dedbbd30b8ea8b1092f8d91085f3bf14001a0fae01b39b06c2cd0691890800280cd201b10101000017b102080301060302240d0c0802030c06060406011205179b0207200005039801160d020a0408040505030c0b01060302160517990204150d151f060704012103010c05179302672402050f040404020203080a020801010201041405178d0204160a04016a01011a05054a1b0702180401030314051789020603061d074e1e1405531c0813120e0516fb021f0801030a01240514060203021107080102120516ef020f018300050fad01e90100080e870102edf6db85b301cba5c0e6c779fcf3d79128f5c78ec128d4a6c7db0dd1ed84eb2000060f8d0197c1b68d04c5f9d6f909000602fe0195d2becb5391b0ff31f0ea9910d0a3b310c2ecd514001010ba010180e6bd0400070fb601b39b06dbaf0691890800280e8801e80102000016a302610204031b07030e04010304020201030101010806040206030402021c05169b021f0c150a0b050c18020b0502050803011005169502021c06010263080510070205016f1c091005169102060403036a160f430804120c14110e05168302130c04160e01010d080405010301030d0401050101010301010201011c0515f3020d1305060201016506051c035f300201100515f102030802120605030267041505010670022201120515ed02020718016b05180206016d02100c0601100515e702080702224c1f03150a01622e02010e0515e502130000000015e30201e300070edb0102f084d6b3c501ccbbbe9cd17ad6f291972993df90e728f2a685dd0ddbf585cd2000060fef019dc69cfb04c9a781ef02bafacb950196c0f1ed53cedbd93295d0cf10dcc5c510cf84f32300101195010180e6bd04000f109001290edc01e20102000014b10255080202071d0b160d0310020a0101020201120514a1020301190902521c583404071308010e05149f021a0501010201720e0e3814031f120c0710051493020108040603021f0e040206040204040302040b010204040718056100050e880113fd020e0405460312033317030a0305020201100513f7020103032a2f04025f2e2100062001f502041202470310042624190a0513ef025d05080202042a26120202010c0513eb02090c16080101010a0602010202010101100513e302051106014602150240090d0a01010e0513d90201020c030741090f05262b0908010e0513c7020f5e001001010b01ab0104dfb9d6d7e302ecbc9ab4d501cabdf29da179bede91c728e0d9d39728bfca85ed0dcaf39bdd0db4fad2d90893abc3eb04c3d1899f350006018a0195869bfd52e781a931d7b3ff10c7e6d510bab6e305be92a105a0b8f703a5a4c701ea868b0184e5af3c97c121b7dd1487eb06d7f906b3df37001101b6012101001801b601269d01010400050bc4011a01b80102c8ef85b305000a01b3016dcfd79104001001af010fc7f0c10ef3d0d708000801a7010503e90193bbe1038eb08d07000503e901a098b3029cc60600060a8c01e092fd01dda8f9070023018b0126010018018b0124cd0112ab0226c581d0fd02cb18da02b90cecab9aff07dacd909905c0dbd4db04a48eb3d501eaf3f1c9018cf8dddf4ea6d0c32efdc9f50fe1aae50fd4c3a705a0b8f70597faeb0393bbe101e092fd7f96b939d1d72082db139b9d06b3df06aec9028fc302848501a2f574af36a726e516811b73000501a501cb01001201a50112a60103000006000701aa0104f5d68bc79b02f9e6edaadd01d1f283ed897df7cf8e9f2a9fc588ef29fd9aafb50e8ac1d8a50df3e2b08108b9c181e304d8eb9db73500060189019ac092c555eadfd133c086971195acdd1187be9b05d7ea8905acd19503b4d99f01f2ce837f96b93eb1a922d4a51295bf06f7a133001101d4012001001801d4011e9f0101000000001da102000c001a01d30102ceea8c8905000a01ce016fce848304001001ca010febfe930ef3d0d708000801c201050480019ae3f30395ccb7070005048001a5b58902a1db9507000502d101e49b8701e1aabb01d3fadf0188f6d1018799bd7f96b961e78360c9875aebbb3ad7b539f8d136c0bd2dd29b2b001a0188012e0100180188011da0010ed102279eb7b58702d118e002b90d8a92bcad07ecbea49b05cdbee38104ae86948f01ef94f6ab018fbfe0cd4fdca7b92feacaef1085f3bf0ff8eea505acd19505a3ffb1039ae3f301e49b877f96b93ad7b520cd811295bf06c2cd068c8f0294b90280e176bd37a527bf16a51a70000501a401d101001201a4010ed00104000016db08000801a6010390c7b2e6b501dec48e80810185c2bbcce72ce59ccab72cc0e999cd0ef789c3bd0edefaefb908fad2c28b04fd8396bf300006018a01a3e79bdd5b80ba8936cd899f1299d8b5128aff830683d58105c0f9c703ceffe720000503d2018b9aff4292a124dfbd1295bf07acd90f001101ae011f01001901ae01da010200000000169702000b001001ad0105e2e3faeb05000501a80102d8e1ecc305000a01a30172f5f9c1040010019f0110a894f10ef3d0d70800080197010503e001a6fc9103a1d0fd02fdc3ab02ae8fc302aaa7c7130024018301230100180183011696010b8f0228b3bbdbed02db18ea02b90dbbe99ecf088aa5c5c904becddfc501f6a1a8f90193e0e5af528b8dd331a0a1e510c2ecd510b5b5f705c0f9c705b886fb03a6fc9101eafded7f96b93cb6a721c8eb1295bf06dbaf068c8f029cd302848579ff38f728d568000803da01db01001201a2010b8b010404000901b4010395988ffde501e18db3c5f101878885a9f72da7c0adc72d82d78dfd0f8d95b9ed0ef4e38ea90987f3a2db0584b1e8cf300006019801a5d9ce8d5c878ef9379defaf12b4cfe512a5e0d3068ccaf105c581d103d4acf70290c2b1018de6dd42f4912595ed14a0fb07b7c906e0a937000f01b4011f01001901b401d50101000006021a45090f0262080e000a02ad011001a60105e784ffcd05000501a10102dae099b505000a019c0173cadde704001001980110b499b70ef3d0d708000801900104fbf09d03a9b49703a4858b02fdc3ab100025018401210100180184011597010ad10228d1a2fd9b02dd18ec02b90dc5e0ff890890a0cc9f04c1f5d58301f7d6ffef0194cde6a952c7d5a531c4cce310cf84f310c1c4a105c581d105bc88bd03a9b49701ecab9b7f96b93ce2f121e1cd14a0fb06e0a906daef029ea5028485019c8355cb28f316a51907b707ab02dd02bd02bb02b9693f2d23150f0907050301110acb0103018800110101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block89 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩,⟨317,1,false⟩],319,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block88 (.cons fangRankSevenAnchor315component_10Block87 (.cons fangRankSevenAnchor315component_10Block82 (.nil))))
      17 1777 0x289f020300070297010bcdb484fcd18b06fb9f9ccae3ed03ef91aca9c5d902a98ab498f6cf63d4bb9cb39f6383bc88a7c5219c93dee6b520e6bff49bd113f7a5b8f0d30b89b19fcce706a497c499db02ecbc9ab4d501cabdf29da179bede91c728e0d9d39728bfca85ed0dcaf39bdd0db4fad2d90893abc3eb04c3d1899f02c8ef85b30195869bfd52e781a931d7b3ff10c7e6d510bab6e305be92a105a0b8f703a5a4c701ea868b0184e5af3c97c121b7dd1487eb06d7f906b3df01b2001101d6012b01001801d601289e0102000005162b01150605130f0402020c0000000705021405020201024a0807071e621e02011229000701010605dd01cb18da02b904beb5b0dbc102d8d39d9da701bfbcbaf3eb72f189df8d26c581d0fd26a5d8caaf0cecab9aff0cd7cbafd307dacd909904a48eb3d53a00060395018cf8dddf4ea6d0c32efdc9f50fe1aae50fd4c3a705a0b8f70597faeb0393bbe101e092fd7f96b939d1d72082db139b9d06b3df06aec9028fc302848501a2f574af36a726e516812148000501e801cb01001201e80126b7010100001fbf08000801ea010c83dfc2a19183079becc1adbdb504819febb5db8102b3f9c0b9e9e767a78ff2d7b766d395bdf8cd22b7dad0f2bd22808bc7b2b914d4cffdab8b0bbd9e9afbbf06b2e1b7c28102f9e6edaadd01d1f283ed897df7cf8e9f2a9fc588ef29fd9aafb50e8ac1d8a50df3e2b08108b9c181e305cdbee38102e8c0aba1019ac092c567d4d0bb33c086971195acdd1187be9b05d7ea8905acd19503b4d99f01f2ce837f96b93eb1a922d4a51295bf06f7a101ae001101aa012a01001801aa011fbe0102000000001eb5020002d118e002b904c8ea95af9302def2f39ca501c2f8dcbab174fbd189b7279eb7b58726fec5d8bd0d8a92bcad0cf582bee907ecbea49b04ae86948f47000602c2018fbfe0cd4fdca7b92feacaef1085f3bf0ff8eea505acd19505a3ffb1039ae3f301e49b877f96b93ad7b520cd811295bf06c2cd068c8f0294b90280e176bd37a527bf16a52045000502c201d101001202c2011eb40102000017b3024d0a040606261a060402010206060a04040103011405179b020603011a0a66091806034e390401030310051799022506010102030d02260608030e060446000501010201160517930206110b1e0601010102150601030101060f06040501011605178d02010103731b640605030b0f080c0517890213091b0a6901031951330b0105040201100516fb0213217317017b01070c0604020c0516ef58000706f90102db18ea02b902e9a7d7eff701c8dd94affb78b7f2cffd28b3bbdbed2892d0efff0dbbe99ecf0da68982e3088aa5c5c904becddfc535000603890193e0e5af528b8dd331a0a1e510c2ecd510b5b5f705c0f9c705b886fb03a6fc9101eafded7f96b93cb6a721c8eb1295bf06dbaf068c8f029cd302848579ff38f728d5420008038a01db01001301e101eb0101000005000701ea0107dee7ff8acbfd04a6b9e385f1a902caa2d583c3ff6ee5ccafb2cf6e8bc78196d524f799babbc524bbc6ae82a11694a8eff0c30ca7dde8e99706cff59e92cd0395988ffde501e18db3c5f101878885a9f72da7c0adc72d82d78dfd0f8d95b9ed0ef4e38ea90987f3a2db059ab2a9e902dae099b501a5d9ce8d67d4d0bb379defaf12b4cfe512a5e0d3068ccaf105c581d103d4acf70290c2b1018de6dd42f4912595ed14a0fb07b7c906e0a901ac000f01a9012901001801a90116a50101000001060081000015e5020002dd18ec02b902ebb29f9aa101c9f19fc7bd7990dfde8b28d1a2fd9b28b09ff4d90dc5e0ff890daff0dd950890a0cc9f04c1f5d58302b6fdf1b10194cde6a952c7d5a531c4cce310cf84f310c1c4a105c581d105bc88bd03a9b49701ecab9b7f96b93ce2f121e1cd14a0fb06e0a906daef029ea5028485019c8355cb28f316a51f07b707ab02dd02bd02bb02b9693f2d23150f09070503011115e40102000014b30213020861070103010e0b080346262401100514b10212061903016e021905462c1802020601100514a1020a02040406040104101202011a0a0102120609021405149f02011a07010201018606046c0316010901011005149302020517020501640d0c0b0106640c240110050a00005a1223120808010101090105060402010303010214000000040a090d5d070e020603037e02010e02c7000b01b40113fd0205080404020216010e0201010201010101030c0202040102180513f70211060b0c021802080703010201010e0513f5021c0903010302021501010c02040302010102040406070101180513ef020704020403040a1a03040203020e04010103120513eb0204050216010148020b04073f09170101100513e3021105024106011719240c090803020201100513d902081614020e03020207020301050401010202120513c7020f01a900170101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block90 (hcut04 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block89 (.cons (fangRankSevenAnchor315component_10Block67 hcut04) (.cons fangRankSevenAnchor315component_10Block66 (.cons fangRankSevenAnchor315component_10Block57 (.cons fangRankSevenAnchor315component_10Block52 (.nil))))))
      19 1984 0x13fb020f0405360d110903380f19010c0513f7021e04021304010c030301030101020602010302010329000504b9011a0513f5020302130202013a1a0207271f070a06040201120513ef020b03030301030e0902010b010201022b000504d101010207050104010301011e0513eb02051301024c0d04010446020208040a01100513e30222021304010b06020101020b3000050ecb01010301140513d907000503bc01031013010504010105070301020202020103160513c7020f18000507ef011001f60105ed96dfa705000501f10102ddcef0df05000a01ec0174c4faf504001001e8010febfe930fc7f0c108000801e00105048801acf6850395ccb7070005048801b2afdf02a1db95029cc6f70b000501c801e1aabb0300050488018efcd7018799bd0184e5af668ff560c9875eecfd3da39339f8d138f4cb2fd49d2d88bf2ca1e52285a72098ad1fceff14b6b113a89b12fc9938001b0194013701001201940113c301220301030104020e02020805030b0103100528fc9f9b9102d107bb02b90dd48ab3db0898ecd29d04c6d8e6c901f9dcf58d0195eaf9bb539efcaf31f8fde910e0ce9910d2ffa305caefb305a3ffb103acf68501eea5910184e5af3da3932285a713a89b06e7bb06bdab0294b9028fc301a5ef5c9333ad17d90d9507ab02d10181001303de0109e10103000010b1021303180b0a04030214010a0510a9020403100a3e030402010b0d42051a0e0510a70205040604010a100c010302360005010101040a0d140510a3021d030105010402150204050401041700052801050c0b160510a10203010b020d3f0402020d0c321501160310051095021b04190402070124000503c50102010102030604020a011605108f020d00000000108d020018001001cc010683b4a4cd05000601c701e7fee6b504000a01c20177ffcce704001001be0110a894f10fc7f0c108000801b6010503ec01b9d39703a1d0fd07000503ec01bbbbb502aaa7c7029cc6f70b0005019e01e882a903000503ec01939bdd018b9aff07000503ec0193e763b7ed5eecfd0800240185012e010012018501108c010887022a97ee809b02db0d000502a00187fa808908b7fcb39f04d7fe8083028191b6ef019aa487a955db92a533b6d7e311a09ff311929da105e08ad105b886fb03b9d39701f5ae9b38000503f2018bf12386cd13f1c90781a906d5f9029cd3028fc301aae55ef133ad18b30dc707ab02db23001303f2010886010400000feb0203010315030245023d170b0212070e050fe102030202010154010c02401e190c050fdb0203010e084005010301302e0b0407040110050fd302160d0e020a02044900051b01020c040710050fcf022004060103190102080105010301010101020c02040516050fcd02040103065429000506da012e1c0a06040310050c00000b060304180503060103030102030303060801011420000a0989011001d2010687edb2bb05000601cd01ea88b19304000a01c80178d890b104001001c40110b499b70fc7f0c108000801bc010503af01bc998103a4858b07000503af01bda49302ac83d1029cc6f70b000501a401e9adbf03000503af019488ab018c81d90184e5af69e1b164819b5eecfd3fbab73c80dd38f4cb1d0021018501300100120185010fc90107e5022ab6fde19d02dd0d000501dd0192a9f5df08be9993b904dbb8d1f50282cf90e9019b95f0bf569ab0a333dcd09511acfd85119ef08705e4a9d705bc88bd03bc998101f6e39d0184e5af3fbab723a0bb14809f0786bf06daef029ea5028fc301abe35fb733ad18c50dd107ab02dd60001403a301e4010300000eed020a0e0604430101010414022a30070e050ee10201042003010201030102010e0103060310050ed702390e011a0c0202020101020802040204020312050ed50218011d020903010402030207030606011058000603a7010ed1020004001001c6010690dfce9705000601c101ee9bc6cf04000a01bc017a8997c504001001b80110cca2c30fc7f0c108000801b0010503a701c1a4d503a8eda707000503a701c0f5cf02afbbe5029cc6f70b0005019801ec83eb01dda8f90195e1c7018dcf8d0184e5af6afcc51600240185012c0100120185010ed00107a9022af59da3a102e10d000501e101a789e18b08cad2d3ed04e2adf5d90285cac4dd019cf9c2eb5798ec9f34a8c0f911c6b7a911b895d305ece7e305c48bc103c1a4d501f9cda10184e5af4097c323d497149dcb0790eb06e4db02a1c9028fc301addf60c333ad18e90de507e102e1600013038c0107a8010400000dcf02050123040d0005010102060c04030e050dcd020604050102020101290104010105020402040603010116050dc50202183e03030102010c0c320c02080c0a020112050dbb02070f093f0403120832160e0404030e0508000000000db9020055001001ab01069e8af7e105000601a601f4b8a6e904000a01a1017c92e2a3040010019d0110f0b0950fc7f0c10800080195010597faeb03c8f69303b089d1038eb08d02c6afe914002c018501250100120185010db80106df022bd2ccc6a702e707bb02b90ec699c28d08dda8f4bb04ecddebaf028a83d2cb019fcefead58d6c699359aaa8f11eccedf11de8e8505f9c4f505d0908703c8f69301fdeca70184e5af41a39524a1e114c9cd07a0ad06f3bd02a6bf028fc301b0d9629536a7199f0e8307e102e71c02cb02bb02b9693f2d23150f09070503010e06dc01040189001f0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block91 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨307,4,true⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block92 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨293,2,true⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block93 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨293,4,true⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block94 (hcut01 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],319,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],295,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons (fangRankSevenAnchor315component_10Block90 hcut04) (.cons hcut02 (.cons (fangRankSevenAnchor315component_10Block32 hcut03) (.cons fangRankSevenAnchor315component_10Block31 (.cons fangRankSevenAnchor315component_10Block30 (.cons fangRankSevenAnchor315component_10Block26 (.cons fangRankSevenAnchor315component_10Block91 (.nil)))))))))
      21 740 0x402040204000604c9010402040204000402040012c50203150c6c081404066d2301010c0512c3020c03040605010325010902082a00050197010101022201160512b502050203214c1306070402060c060670200401120512af020706070325610801040d09010a013c3018080203140512ab02064a1c26044209450104431e06060e0512a502010101020e0b06030262090f0a07056804020b150201160512a36700050488011701710101030e0c05650e140e011205129d020f000000001295021502020521030102040102040204042a000503d801060116051287020512073a07010303020e010748120403100512850202100402020245020b07391616030e0511f9026c02012f03510106040103010c0511f50203080748040d0701065808010c0511ef02040204190c0b01040406010701030203100511e902050c040202020e07010d040172000502af010307030204010203011a0511e1020f00000fb30203120f02581202220450290b06070e050f9f0212012563091c084a0f11110116010e050f9d0205000000000f93020705020a08063a07011d012c121a040510050f8d02090402020114040230120402560a180110050f8b022e1a0208010204010401010206040204050212050ef90205060102090d450101611004018f0005018b01f3020900000ef50203080c73020401022601840a030c050ef302060106010122046703010a1b6a1a0206040112050eed020402021b65106c190c0d031004010e050ee102120102010222610601020110134a1133040112050800000c0702012159030a0602100c064811140225126e0009018d010ed7020b0d2202020401020902020a02030e050ed5024101031b06040302020101010101040202040a0514050ed1020304020215064203010141190502160310050ecf0237040203010302020a0e060103015200061d010103160118050ecb0215034515042a0f1a050b0a050ec5020103010202140241014614051d030e050eb7020d2c00210101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block95 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨283,1,false⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block96 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨281,2,true⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block97 (hcut01 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],319,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons (fangRankSevenAnchor315component_10Block94 hcut01 hcut02 hcut03 hcut04) (.cons fangRankSevenAnchor315component_10Block92 (.cons fangRankSevenAnchor315component_10Block93 (.cons fangRankSevenAnchor315component_10Block95 (.nil)))))
      17 33 0x602011628012e1c01080201040202001101010504010402040300060101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block98 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨277,1,false⟩],353,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨176, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block99 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨271,1,false⟩],359,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨179, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block100 (hcut01 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],319,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],273,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons (fangRankSevenAnchor315component_10Block97 hcut01 hcut02 hcut03 hcut04) (.cons fangRankSevenAnchor315component_10Block96 (.cons fangRankSevenAnchor315component_10Block98 (.nil))))
      23 34 0x40202001c3c01203401120201040202001f01010504010402040300080101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block101 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨269,2,true⟩],359,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨179, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block102 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨269,4,true⟩],359,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨179, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block103 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨269,4,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block102 (.nil))
      26 13 0x1a020104020200310101000100
      (by decide) ⟨135, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block104 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨269,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block103 (.cons fangRankSevenAnchor315component_10Block101 (.nil)))
      28 19 0x1a020104020200310101050401040204000400
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block105 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨263,4,true⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block106 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨263,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block105 (.nil))
      32 25 0x1a020105400102010039010100040204020400040204000b00
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block107 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨257,2,true⟩],373,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨186, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block108 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨257,4,true⟩],373,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨186, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block109 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨257,4,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block108 (.nil))
      34 13 0x22020104020200410101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block110 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨257,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block109 (.cons fangRankSevenAnchor315component_10Block107 (.nil)))
      36 19 0x22020104020200410101050401040204000400
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block111 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨251,2,true⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block112 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨251,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block111 (.nil))
      39 19 0x28020104020200470101050401040204000400
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block113 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨241,1,false⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block114 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨241,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block113 (.nil))
      41 13 0x2a0201040202004f0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block115 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨239,2,true⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block116 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨239,4,true⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block117 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨239,4,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block116 (.nil))
      44 13 0x2e020104020200550101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block118 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨239,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block117 (.cons fangRankSevenAnchor315component_10Block115 (.nil)))
      46 19 0x2e020104020200550101050401040204000400
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block119 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨233,4,true⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block120 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨233,4,true⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block119 (.nil))
      47 13 0x300201040202005b0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block121 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨229,4,true⟩],403,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block122 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨229,4,true⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block121 (.nil))
      47 13 0x300201040202005b0101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block123 (hcut01 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],319,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],231,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block118 (.cons fangRankSevenAnchor315component_10Block114 (.cons fangRankSevenAnchor315component_10Block112 (.cons fangRankSevenAnchor315component_10Block110 (.cons fangRankSevenAnchor315component_10Block106 (.cons fangRankSevenAnchor315component_10Block104 (.cons (fangRankSevenAnchor315component_10Block100 hcut01 hcut02 hcut03 hcut04) (.cons fangRankSevenAnchor315component_10Block99 (.cons fangRankSevenAnchor315component_10Block120 (.nil))))))))))
      39 26 0xa2a0104020200070401000100180201040202004b0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block124 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨227,2,true⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      46 13 0x30020104020200590101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block125 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨227,2,true⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block124 (.nil))
      47 13 0x300201040202005b0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block126 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨227,4,true⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      46 13 0x30020104020200590101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block127 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨227,4,true⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block126 (.nil))
      47 13 0x300201040202005b0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block128 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨223,4,true⟩],421,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      46 13 0x30020104020200590101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block129 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨223,4,true⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block128 (.nil))
      47 13 0x300201040202005b0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block130 (hcut01 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],319,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],225,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons (fangRankSevenAnchor315component_10Block123 hcut01 hcut02 hcut03 hcut04) (.cons fangRankSevenAnchor315component_10Block122 (.cons fangRankSevenAnchor315component_10Block125 (.cons fangRankSevenAnchor315component_10Block127 (.nil)))))
      15 47 0x122001123e01082401130101050401061c010514010201000701010710010402040204000402040900060101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block131 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨211,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block132 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨211,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block131 (.nil))
      47 13 0x300201040202005b0101000100
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block133 (hcut01 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],319,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],211,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons (fangRankSevenAnchor315component_10Block130 hcut01 hcut02 hcut03 hcut04) (.cons fangRankSevenAnchor315component_10Block129 (.cons fangRankSevenAnchor315component_10Block132 (.nil))))
      30 41 0x1002012c48011c2c010a02010522010201001501010710010402040204000402040900060101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block134 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨199,4,true⟩],493,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      46 13 0x30020104020200590101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block135 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨199,4,true⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block134 (.nil))
      47 13 0x300201040202005b0101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block136 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨197,2,true⟩],501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      46 13 0x30020104020200590101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block137 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨197,2,true⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block136 (.nil))
      48 13 0x300201040202005d0101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block138 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨197,4,true⟩],501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      46 13 0x30020104020200590101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block139 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨197,4,true⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block138 (.nil))
      48 13 0x300201040202005d0101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block140 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨197,4,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block139 (.nil))
      42 17 0x2c0201040202004f010100040204000500
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block141 (hcut01 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],319,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],199,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons (fangRankSevenAnchor315component_10Block133 hcut01 hcut02 hcut03 hcut04) (.cons fangRankSevenAnchor315component_10Block135 (.nil)))
      44 31 0x2602010556010201004b0101050e0104020402040004020400000000000e00
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block142 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨193,1,false⟩],521,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      46 13 0x32020104020200590101000100
      (by decide) ⟨260, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block143 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨193,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block142 (.nil))
      48 13 0x300201040202005d0101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem fangRankSevenAnchor315component_10Block144 (hcut01 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],319,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],195,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons (fangRankSevenAnchor315component_10Block141 hcut01 hcut02 hcut03 hcut04) (.cons fangRankSevenAnchor315component_10Block140 (.cons fangRankSevenAnchor315component_10Block137 (.nil))))
      45 23 0x2c0201040202004f010105040104020400000000000800
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block145 (hcut01 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],319,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],193,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons (fangRankSevenAnchor315component_10Block144 hcut01 hcut02 hcut03 hcut04) (.cons fangRankSevenAnchor315component_10Block143 (.nil)))
      45 13 0x2e020104020200570101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block146 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨179,4,true⟩],589,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.nil)
      47 13 0x300201040202005b0101000100
      (by decide) ⟨294, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block147 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨179,4,true⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block146 (.nil))
      47 13 0x300201040202005b0101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block148 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨179,4,true⟩],269,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons fangRankSevenAnchor315component_10Block147 (.nil))
      47 13 0x320201040202005b0101000100
      (by decide) ⟨134, rfl⟩ (by decide +kernel)

  private theorem fangRankSevenAnchor315component_10Block149 (hcut01 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],319,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkJointExponentBlock_closes (B := 10 ^ 21) (.cons (fangRankSevenAnchor315component_10Block145 hcut01 hcut02 hcut03 hcut04) (.cons fangRankSevenAnchor315component_10Block148 (.nil)))
      12 30 0x40204020005000b38011a10010d060102040004020406000a0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

theorem fangRankSevenAnchor315component_10_closed (hcut01 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨311,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],319,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨317,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩,⟨313,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,2,true⟩,⟨5,1,true⟩,⟨7,1,true⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  (fangRankSevenAnchor315component_10Block149 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem proofOfStep : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1.H1 := by
  change (rawFangClosedBelow [(3, 2, true), (5, 1, true), (7, 1, true), (311, 1, false)] 313 3 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 2, true), (5, 1, true), (7, 1, true)] 319 4 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 2, true), (5, 1, true), (7, 1, true), (317, 1, false)] 339 3 (10 ^ 21) ∧
    rawFangClosedBelow [(3, 2, true), (5, 1, true), (7, 1, true), (313, 1, false)] 339 3 (10 ^ 21)) → rawFangClosedBelow [(3, 2, true), (5, 1, true), (7, 1, true)] 175 4 (10 ^ 21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (fangRankSevenAnchor315component_10_closed hcut01 hcut02 hcut03 hcut04)

end FangRankSevenLeafE4CF29F5284125E8

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1.H1 :=
  FangRankSevenLeafE4CF29F5284125E8.proofOfStep
